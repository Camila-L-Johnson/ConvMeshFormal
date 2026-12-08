/-
ConvMeshSpec/HierarchicalSlotsAndHealth.lean
============================================
Module 2 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Models depth-1 hierarchical compute slots (`EXCLUSIVE_DRAIN` vs. child slots),
parametric post-release hardware health verification (`TAINTED_RECOVERY`) with
taint persistence across child releases, cascading-failure containment across
`k` queued waiters, and transition-level monotonic lease renewal / stale-PID reap.
-/

namespace ConvMeshSpec

/-- Lifecycle health/drain state of a hierarchical compute slot. -/
inductive SlotHealthState where
  | cleanFree
  | held
  | exclusiveDrain
  | taintedRecovery
  deriving DecidableEq, Repr

/-- Configurable workstation hardware health thresholds (zero hardcoded host numbers). -/
structure HealthThresholds where
  max_vram_delta_x100 : Nat
  min_ram_avail_mb : Nat
  deriving DecidableEq, Repr

/-- Hardware telemetry sample collected at slot release or taint-clear probe. -/
structure HealthSample where
  finite_ok : Bool
  vram_delta_x100 : Nat
  ram_avail_mb : Nat
  custom_probe_ok : Bool
  deriving DecidableEq, Repr

/-- Parametric post-job health verdict: clean iff every threshold holds simultaneously. -/
def isHealthSampleClean (cfg : HealthThresholds) (smp : HealthSample) : Bool :=
  smp.finite_ok &&
  decide (smp.vram_delta_x100 ≤ cfg.max_vram_delta_x100) &&
  decide (cfg.min_ram_avail_mb ≤ smp.ram_avail_mb) &&
  smp.custom_probe_ok

/-- Resulting slot state after a health-gated release. -/
def evalReleaseHealth (cfg : HealthThresholds) (smp : HealthSample) : SlotHealthState :=
  if isHealthSampleClean cfg smp then .cleanFree else .taintedRecovery

/-- Next FIFO waiter admission predicate for a single slot. -/
def nextWaiterAdmitted : SlotHealthState → Bool
  | .cleanFree => true
  | .held => false
  | .exclusiveDrain => false
  | .taintedRecovery => false

/-- Count of `k` subsequent queued waiters blocked under a given slot health state. -/
def blockedWaiters (hs : SlotHealthState) : Nat → Nat
  | 0 => 0
  | k + 1 => (if nextWaiterAdmitted hs then 0 else 1) + blockedWaiters hs k

/-- Depth-1 parent/child slot hierarchy state (`parent` owns `active_children`). -/
structure SlotTreeState where
  parent_state : SlotHealthState
  active_children : Nat
  fencing_token : Nat
  deriving DecidableEq, Repr

def SlotTreeState.init : SlotTreeState :=
  { parent_state := .cleanFree
    active_children := 0
    fencing_token := 0 }

/-- Depth-1 parent `EXCLUSIVE_DRAIN` admission requires zero active children and clean parent. -/
def drainAdmitted (st : SlotTreeState) : Bool :=
  decide (st.parent_state = .cleanFree) && decide (st.active_children = 0)

/-- Child slot admission is forbidden whenever parent is draining or tainted. -/
def childAdmitted (st : SlotTreeState) : Bool :=
  decide (st.parent_state = .cleanFree) || decide (st.parent_state = .held)

/-- Actions on the depth-1 hierarchical compute slot tree. -/
inductive TreeAction where
  | claimChild
  | releaseChild (cfg : HealthThresholds) (smp : HealthSample)
  | claimDrain
  | releaseDrain (cfg : HealthThresholds) (smp : HealthSample)
  | clearTaint (cfg : HealthThresholds) (smp : HealthSample)
  deriving DecidableEq, Repr

/-- Small-step semantics for depth-1 hierarchical slot claims, drains, and sticky health taints. -/
inductive TreeStep : SlotTreeState → TreeAction → SlotTreeState → Prop where
  | claim_child (st : SlotTreeState)
      (h_ok : childAdmitted st = true) :
      TreeStep st .claimChild
        { parent_state := .held
          active_children := st.active_children + 1
          fencing_token := st.fencing_token + 1 }
  | release_child (st : SlotTreeState) (cfg : HealthThresholds) (smp : HealthSample)
      (h_pos : 0 < st.active_children)
      (h_not_drain : st.parent_state ≠ .exclusiveDrain) :
      TreeStep st (.releaseChild cfg smp)
        { parent_state :=
            if st.parent_state = .taintedRecovery then
              .taintedRecovery
            else if isHealthSampleClean cfg smp then
              (if st.active_children - 1 = 0 then .cleanFree else .held)
            else
              .taintedRecovery
          active_children := st.active_children - 1
          fencing_token := st.fencing_token + 1 }
  | claim_drain (st : SlotTreeState)
      (h_ok : drainAdmitted st = true) :
      TreeStep st .claimDrain
        { parent_state := .exclusiveDrain
          active_children := 0
          fencing_token := st.fencing_token + 1 }
  | release_drain (st : SlotTreeState) (cfg : HealthThresholds) (smp : HealthSample)
      (h_drain : st.parent_state = .exclusiveDrain) :
      TreeStep st (.releaseDrain cfg smp)
        { parent_state := evalReleaseHealth cfg smp
          active_children := st.active_children
          fencing_token := st.fencing_token + 1 }
  | clear_taint (st : SlotTreeState) (cfg : HealthThresholds) (smp : HealthSample)
      (h_taint : st.parent_state = .taintedRecovery)
      (h_zero : st.active_children = 0)
      (h_clean : isHealthSampleClean cfg smp = true) :
      TreeStep st (.clearTaint cfg smp)
        { parent_state := .cleanFree
          active_children := 0
          fencing_token := st.fencing_token + 1 }

/-- Multi-step reachability on the depth-1 slot hierarchy. -/
inductive TreeReachable : SlotTreeState → SlotTreeState → Prop where
  | refl (st : SlotTreeState) : TreeReachable st st
  | step {s1 s2 s3 : SlotTreeState} {a : TreeAction}
      (h_reach : TreeReachable s1 s2)
      (h_step : TreeStep s2 a s3) :
      TreeReachable s1 s3

/-- Depth-1 drain mutual exclusion invariant. -/
def DrainExclusionInv (st : SlotTreeState) : Prop :=
  st.parent_state = .exclusiveDrain → st.active_children = 0

private theorem drainExclusionInv_step {s1 s2 : SlotTreeState} {a : TreeAction}
    (_ : DrainExclusionInv s1) (h_step : TreeStep s1 a s2) :
    DrainExclusionInv s2 := by
  cases h_step with
  | claim_child h_ok =>
    intro h_eq
    cases h_eq
  | release_child cfg smp h_pos h_nd =>
    intro h_eq
    dsimp only at h_eq
    by_cases h_tr : s1.parent_state = .taintedRecovery
    · simp [h_tr] at h_eq
    · simp [h_tr] at h_eq
      cases hc : isHealthSampleClean cfg smp with
      | true =>
        rw [hc] at h_eq
        simp only [↓reduceIte] at h_eq
        split at h_eq <;> cases h_eq
      | false =>
        rw [hc] at h_eq
        simp only [Bool.false_eq_true, ↓reduceIte] at h_eq
        cases h_eq
  | claim_drain h_ok =>
    intro _
    rfl
  | release_drain cfg smp h_drain =>
    intro h_eq
    dsimp only at h_eq
    unfold evalReleaseHealth at h_eq
    split at h_eq <;> cases h_eq
  | clear_taint cfg smp h_t h_z h_c =>
    intro h_eq
    cases h_eq

/--
Theorem 4: Inductive Depth-1 Hierarchical Drain Exclusion.
(1) Across every reachable execution from `SlotTreeState.init`, holding
    `EXCLUSIVE_DRAIN` implies `active_children = 0`.
(2) While `parent_state = .exclusiveDrain`, `childAdmitted` is `false` (blocking
    all child slot admissions until drain release).
(3) Admitting a fresh drain implies `active_children = 0`.
-/
theorem thm4_hierarchical_drain_exclusion
    (st : SlotTreeState)
    (h_reach : TreeReachable SlotTreeState.init st) :
    DrainExclusionInv st ∧
    (st.parent_state = .exclusiveDrain → childAdmitted st = false) ∧
    (drainAdmitted st = true → st.active_children = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · induction h_reach with
    | refl =>
      intro h_eq
      cases h_eq
    | step _ h_step ih =>
      exact drainExclusionInv_step ih h_step
  · intro h_dr
    unfold childAdmitted
    rw [h_dr]
    rfl
  · intro h_da
    unfold drainAdmitted at h_da
    simp [Bool.and_eq_true, decide_eq_true_eq] at h_da
    exact h_da.2

/--
Theorem 5: Health-Gated TAINTED_RECOVERY, Sticky Taint Persistence & Cascading-Failure Containment.
Whenever any release health predicate fails (non-finite telemetry, VRAM delta
exceeding threshold, low host RAM, or failed custom probe):
(1) `evalReleaseHealth` transitions the slot to `.taintedRecovery`;
(2) `nextWaiterAdmitted .taintedRecovery = false` and `blockedWaiters .taintedRecovery k = k`;
(3) No `TreeStep` can execute `.clearTaint cfg smp` under the failing sample;
(4) Once `st.parent_state = .taintedRecovery`, NO `TreeStep` (including sibling
    `releaseChild` transitions) can exit `.taintedRecovery` except `.clearTaint`
    with a verified clean health sample (`isHealthSampleClean = true`).
-/
theorem thm5_health_gated_tainted_recovery
    (cfg : HealthThresholds) (smp : HealthSample) (k : Nat)
    (st : SlotTreeState)
    (h_unhealthy :
      smp.finite_ok = false ∨
      cfg.max_vram_delta_x100 < smp.vram_delta_x100 ∨
      smp.ram_avail_mb < cfg.min_ram_avail_mb ∨
      smp.custom_probe_ok = false) :
    isHealthSampleClean cfg smp = false ∧
    evalReleaseHealth cfg smp = .taintedRecovery ∧
    nextWaiterAdmitted .taintedRecovery = false ∧
    blockedWaiters .taintedRecovery k = k ∧
    (∀ st', ¬ TreeStep st (.clearTaint cfg smp) st') ∧
    (st.parent_state = .taintedRecovery →
      ∀ a st', TreeStep st a st' → st'.parent_state ≠ .taintedRecovery →
        ∃ cfg' smp', a = .clearTaint cfg' smp' ∧ isHealthSampleClean cfg' smp' = true) := by
  have h_clean_false : isHealthSampleClean cfg smp = false := by
    unfold isHealthSampleClean
    rcases h_unhealthy with h_fin | h_vram | h_ram | h_cust
    · rw [h_fin]; simp
    · have h_dec : decide (smp.vram_delta_x100 ≤ cfg.max_vram_delta_x100) = false :=
        decide_eq_false (by omega)
      simp [h_dec]
    · have h_dec : decide (cfg.min_ram_avail_mb ≤ smp.ram_avail_mb) = false :=
        decide_eq_false (by omega)
      simp [h_dec]
    · rw [h_cust]; simp
  refine ⟨h_clean_false, ?_, rfl, ?_, ?_, ?_⟩
  · unfold evalReleaseHealth
    simp [h_clean_false]
  · induction k with
    | zero => rfl
    | succ m ih =>
      unfold blockedWaiters
      simp [nextWaiterAdmitted, ih]
      omega
  · intro st' h_step
    cases h_step with
    | clear_taint _ _ _ _ h_clean =>
      rw [h_clean_false] at h_clean
      cases h_clean
  · intro h_taint a st' h_step h_exit
    cases h_step with
    | claim_child h_ok =>
      unfold childAdmitted at h_ok
      rw [h_taint] at h_ok
      simp at h_ok
    | release_child cfg' smp' h_pos h_nd =>
      exfalso
      apply h_exit
      simp [h_taint]
    | claim_drain h_ok =>
      unfold drainAdmitted at h_ok
      rw [h_taint] at h_ok
      simp at h_ok
    | release_drain cfg' smp' h_dr =>
      rw [h_taint] at h_dr
      cases h_dr
    | clear_taint cfg' smp' _ _ h_c =>
      exact ⟨cfg', smp', rfl, h_c⟩

/-- Compute-slot lease record tracking expiry, PID, owner, and fencing token. -/
structure SlotLeaseState where
  owner_cid : Nat
  holder_pid : Nat
  expires_ns : Nat
  fencing_token : Nat
  deriving DecidableEq, Repr

/-- Lease renewal & dead-PID / TTL-expired reap predicate. -/
def leaseReapable (expires_ns now_ns holder_pid : Nat) (pid_alive : Bool) : Bool :=
  decide (expires_ns ≤ now_ns) || (decide (holder_pid ≠ 0) && !pid_alive)

/-- Small-step renewal and stale-PID/TTL reap transitions on a compute slot lease. -/
inductive SlotLeaseStep : SlotLeaseState → SlotLeaseState → Prop where
  | renew (st : SlotLeaseState) (new_exp_ns : Nat) :
      SlotLeaseStep st { st with expires_ns := max new_exp_ns st.expires_ns }
  | reap_and_regrant (st : SlotLeaseState) (new_owner new_pid now_ns ttl_ns : Nat) (pid_alive : Bool)
      (h_reap : leaseReapable st.expires_ns now_ns st.holder_pid pid_alive = true)
      (h_ttl : 0 < ttl_ns) :
      SlotLeaseStep st
        { owner_cid := new_owner
          holder_pid := new_pid
          expires_ns := now_ns + ttl_ns
          fencing_token := st.fencing_token + 1 }

/--
Theorem 6: Monotonic Same-Owner Lease Renewal & Fencing-Safe Stale Reap.
(1) Same-owner `SlotLeaseStep.renew` never shortens `expires_ns` and preserves `fencing_token`.
(2) Whenever a lease is expired (`st.expires_ns ≤ now_ns`) or owned by a dead OS PID
    (`st.holder_pid ≠ 0` and `pid_alive = false`), `leaseReapable` holds and
    `SlotLeaseStep.reap_and_regrant` exists transitioning to a fresh owner with
    strictly advancing fencing token (`st.fencing_token < st'.fencing_token`) and
    positive remaining TTL (`now_ns < st'.expires_ns`).
-/
theorem thm6_monotonic_lease_renewal_and_reap
    (st : SlotLeaseState)
    (new_exp new_owner new_pid now_ns ttl_ns : Nat)
    (pid_alive : Bool)
    (h_stale : st.expires_ns ≤ now_ns ∨ (st.holder_pid ≠ 0 ∧ pid_alive = false))
    (h_ttl : 0 < ttl_ns) :
    (∃ st_ren : SlotLeaseState,
      SlotLeaseStep st st_ren ∧
      st.expires_ns ≤ st_ren.expires_ns ∧
      st_ren.fencing_token = st.fencing_token) ∧
    leaseReapable st.expires_ns now_ns st.holder_pid pid_alive = true ∧
    (∃ st_reap : SlotLeaseState,
      SlotLeaseStep st st_reap ∧
      st_reap.owner_cid = new_owner ∧
      st.fencing_token < st_reap.fencing_token ∧
      now_ns < st_reap.expires_ns) := by
  have h_reap : leaseReapable st.expires_ns now_ns st.holder_pid pid_alive = true := by
    unfold leaseReapable
    rcases h_stale with h_exp | ⟨h_pid, h_dead⟩
    · have h_d : decide (st.expires_ns ≤ now_ns) = true := decide_eq_true h_exp
      simp [h_d]
    · have h_d : decide (st.holder_pid ≠ 0) = true := decide_eq_true h_pid
      simp [h_d, h_dead]
  refine ⟨⟨{ st with expires_ns := max new_exp st.expires_ns },
            SlotLeaseStep.renew st new_exp,
            Nat.le_max_right new_exp st.expires_ns,
            rfl⟩,
          h_reap,
          ⟨{ owner_cid := new_owner
             holder_pid := new_pid
             expires_ns := now_ns + ttl_ns
             fencing_token := st.fencing_token + 1 },
           SlotLeaseStep.reap_and_regrant st new_owner new_pid now_ns ttl_ns pid_alive h_reap h_ttl,
           rfl,
           by dsimp; omega,
           by dsimp; omega⟩⟩

end ConvMeshSpec
