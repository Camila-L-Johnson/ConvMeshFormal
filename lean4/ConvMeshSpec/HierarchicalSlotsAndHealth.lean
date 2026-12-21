/-
ConvMeshSpec/HierarchicalSlotsAndHealth.lean
============================================
Module 2 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Models depth-1 hierarchical compute slots (`EXCLUSIVE_DRAIN` vs. child slots),
globally parameterized post-release hardware health verification (`TAINTED_RECOVERY`),
batch dead-PID eviction taint preservation, multi-child taint-set clearing,
owner-checked monotonic lease renewal / stale-PID reap, and drain-waiter bounded liveness.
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

/-- Actions on the depth-1 hierarchical compute slot tree under a fixed threshold config. -/
inductive TreeAction where
  | claimChild
  | releaseChild (smp : HealthSample)
  | claimDrain
  | releaseDrain (smp : HealthSample)
  | clearTaint (smp : HealthSample)
  deriving DecidableEq, Repr

/-- Small-step semantics for depth-1 hierarchical slot claims, drains, and sticky health taints. -/
inductive TreeStep (cfg : HealthThresholds) : SlotTreeState → TreeAction → SlotTreeState → Prop where
  | claim_child (st : SlotTreeState)
      (h_ok : childAdmitted st = true) :
      TreeStep cfg st .claimChild
        { parent_state := .held
          active_children := st.active_children + 1
          fencing_token := st.fencing_token + 1 }
  | release_child (st : SlotTreeState) (smp : HealthSample)
      (h_pos : 0 < st.active_children)
      (h_not_drain : st.parent_state ≠ .exclusiveDrain) :
      TreeStep cfg st (.releaseChild smp)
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
      TreeStep cfg st .claimDrain
        { parent_state := .exclusiveDrain
          active_children := st.active_children
          fencing_token := st.fencing_token + 1 }
  | release_drain (st : SlotTreeState) (smp : HealthSample)
      (h_drain : st.parent_state = .exclusiveDrain) :
      TreeStep cfg st (.releaseDrain smp)
        { parent_state := evalReleaseHealth cfg smp
          active_children := st.active_children
          fencing_token := st.fencing_token + 1 }
  | clear_taint (st : SlotTreeState) (smp : HealthSample)
      (h_taint : st.parent_state = .taintedRecovery)
      (h_zero : st.active_children = 0)
      (h_clean : isHealthSampleClean cfg smp = true) :
      TreeStep cfg st (.clearTaint smp)
        { parent_state := .cleanFree
          active_children := 0
          fencing_token := st.fencing_token + 1 }

/-- Multi-step reachability on the depth-1 slot hierarchy under global `cfg`. -/
inductive TreeReachable (cfg : HealthThresholds) : SlotTreeState → SlotTreeState → Prop where
  | refl (st : SlotTreeState) : TreeReachable cfg st st
  | step {s1 s2 s3 : SlotTreeState} {a : TreeAction}
      (h_reach : TreeReachable cfg s1 s2)
      (h_step : TreeStep cfg s2 a s3) :
      TreeReachable cfg s1 s3

/-- Depth-1 drain mutual exclusion invariant. -/
def DrainExclusionInv (st : SlotTreeState) : Prop :=
  st.parent_state = .exclusiveDrain → st.active_children = 0

private theorem drainExclusionInv_step {cfg : HealthThresholds}
    {s1 s2 : SlotTreeState} {a : TreeAction}
    (_ : DrainExclusionInv s1) (h_step : TreeStep cfg s1 a s2) :
    DrainExclusionInv s2 := by
  cases h_step with
  | claim_child _ =>
    intro h_eq
    cases h_eq
  | release_child smp _ _ =>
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
    unfold drainAdmitted at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_ok
    exact h_ok.2
  | release_drain _ _ =>
    intro h_eq
    dsimp only at h_eq
    unfold evalReleaseHealth at h_eq
    split at h_eq <;> cases h_eq
  | clear_taint _ _ _ _ =>
    intro h_eq
    cases h_eq

/--
Theorem 4: Inductive Depth-1 Hierarchical Drain Exclusion.
Across every reachable execution under global `cfg` from `SlotTreeState.init`,
holding `EXCLUSIVE_DRAIN` implies `active_children = 0`, blocks child claims,
and admitting a fresh drain requires `active_children = 0`.
-/
theorem thm4_hierarchical_drain_exclusion
    (cfg : HealthThresholds)
    (st : SlotTreeState)
    (h_reach : TreeReachable cfg SlotTreeState.init st) :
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
Under fixed global thresholds `cfg`, any unhealthy release sample transitions to
`.taintedRecovery`, blocks all `k` queued waiters, rejects `.clearTaint smp`, and
cannot exit `.taintedRecovery` except via `.clearTaint smp'` clean under `cfg`.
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
    (∀ st', ¬ TreeStep cfg st (.clearTaint smp) st') ∧
    (st.parent_state = .taintedRecovery →
      ∀ a st', TreeStep cfg st a st' → st'.parent_state ≠ .taintedRecovery →
        ∃ smp', a = .clearTaint smp' ∧ isHealthSampleClean cfg smp' = true) := by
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
    cases h_step
    simp_all
  · intro h_taint a st' h_step h_exit
    cases h_step with
    | claim_child h_ok =>
      unfold childAdmitted at h_ok
      rw [h_taint] at h_ok
      simp at h_ok
    | release_child _ _ _ =>
      exfalso
      apply h_exit
      simp [h_taint]
    | claim_drain h_ok =>
      unfold drainAdmitted at h_ok
      rw [h_taint] at h_ok
      simp at h_ok
    | release_drain _ h_dr =>
      rw [h_taint] at h_dr
      cases h_dr
    | clear_taint smp' _ _ h_c =>
      exact ⟨smp', rfl, h_c⟩

/-- Child slot record inspected during batch dead-PID eviction. -/
structure ChildSlotRec where
  is_dead : Bool
  health_gated : Bool
  sample : HealthSample
  deriving DecidableEq, Repr

/-- True iff a dead health-gated child failed its post-exit health probe. -/
def childEvictionTaints (cfg : HealthThresholds) (c : ChildSlotRec) : Bool :=
  c.is_dead && c.health_gated && !(isHealthSampleClean cfg c.sample)

/-- True iff any child in an eviction batch taints the shared parent slot. -/
def anyChildTaints (cfg : HealthThresholds) : List ChildSlotRec → Bool
  | [] => false
  | c :: rest => childEvictionTaints cfg c || anyChildTaints cfg rest

/-- Count of surviving live children after scanning an eviction batch. -/
def liveChildCount : List ChildSlotRec → Nat
  | [] => 0
  | c :: rest => (if c.is_dead then 0 else 1) + liveChildCount rest

/-- Batch dead-PID eviction guarding `SHARED_PARENT` cleanup on clean parent & zero tainted children. -/
def batchEvict
    (cfg : HealthThresholds) (st : SlotTreeState) (children : List ChildSlotRec) :
    SlotTreeState :=
  let rem := liveChildCount children
  let tainted := anyChildTaints cfg children
  let next_parent :=
    if decide (st.parent_state = .taintedRecovery) || tainted then
      .taintedRecovery
    else if decide (st.parent_state = .held) && decide (rem = 0) then
      .cleanFree
    else
      st.parent_state
  { parent_state := next_parent
    active_children := rem
    fencing_token := st.fencing_token + 1 }

private theorem anyChildTaints_of_mem
    (cfg : HealthThresholds) (children : List ChildSlotRec) (c : ChildSlotRec)
    (h_mem : c ∈ children)
    (h_taint : childEvictionTaints cfg c = true) :
    anyChildTaints cfg children = true := by
  induction children with
  | nil => cases h_mem
  | cons hd tl ih =>
    unfold anyChildTaints
    cases h_mem with
    | head =>
      rw [h_taint]
      rfl
    | tail _ h_tl =>
      rw [ih h_tl, Bool.or_true]

/--
Theorem 5b: Batch Dead-PID Eviction Preserves Parent Taint.
If any dead, health-gated child in the eviction batch fails `isHealthSampleClean`,
`batchEvict` transitions/retains `parent_state = .taintedRecovery` and blocks
`drainAdmitted` regardless of whether remaining live children drop to zero.
-/
theorem thm5b_batch_eviction_preserves_parent_taint
    (cfg : HealthThresholds) (st : SlotTreeState)
    (children : List ChildSlotRec) (c : ChildSlotRec)
    (h_mem : c ∈ children)
    (h_dead : c.is_dead = true)
    (h_gated : c.health_gated = true)
    (h_dirty : isHealthSampleClean cfg c.sample = false) :
    (batchEvict cfg st children).parent_state = .taintedRecovery ∧
    drainAdmitted (batchEvict cfg st children) = false := by
  have h_ct : childEvictionTaints cfg c = true := by
    unfold childEvictionTaints
    rw [h_dead, h_gated, h_dirty]
    rfl
  have h_any : anyChildTaints cfg children = true :=
    anyChildTaints_of_mem cfg children c h_mem h_ct
  have h_parent : (batchEvict cfg st children).parent_state = .taintedRecovery := by
    unfold batchEvict
    simp [h_any]
  refine ⟨h_parent, ?_⟩
  unfold drainAdmitted
  rw [h_parent]
  rfl

/-- Provenance of parent slot taint separating direct parent faults from child taint sets. -/
inductive ParentTaintOrigin where
  | none
  | directParent
  | childSet (tainted : List Nat)
  deriving DecidableEq, Repr

/-- Clear one child ID from parent taint provenance and compute the resulting parent state. -/
def clearChildTaint
    (cid : Nat) (active_children : Nat) (orig : ParentTaintOrigin) :
    SlotHealthState × ParentTaintOrigin :=
  match orig with
  | .none =>
    (if active_children = 0 then .cleanFree else .held, .none)
  | .directParent =>
    (.taintedRecovery, .directParent)
  | .childSet ts =>
    let rem := ts.filter (fun x => decide (x ≠ cid))
    if rem.isEmpty then
      (if active_children = 0 then .cleanFree else .held, .none)
    else
      (.taintedRecovery, .childSet rem)

/--
Theorem 5c: Multi-Child Taint-Set Clear Completeness & Direct-Parent Isolation.
For distinct tainted children `c1 ≠ c2`: clearing only `c1` keeps `.taintedRecovery`,
clearing both in either order with `active_children = 0` restores `.cleanFree`, and
child-level clears never clear a `.directParent` taint.
-/
theorem thm5c_multichild_taint_set_clear_completeness
    (c1 c2 c active_children : Nat)
    (h_ne : c1 ≠ c2) :
    (clearChildTaint c1 active_children (.childSet [c1, c2])).1 = .taintedRecovery ∧
    (let r1 := clearChildTaint c1 0 (.childSet [c1, c2])
     clearChildTaint c2 0 r1.2 = (.cleanFree, .none)) ∧
    (let r2 := clearChildTaint c2 0 (.childSet [c1, c2])
     clearChildTaint c1 0 r2.2 = (.cleanFree, .none)) ∧
    clearChildTaint c active_children .directParent = (.taintedRecovery, .directParent) := by
  have h_ne_symm : c2 ≠ c1 := fun h => h_ne h.symm
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold clearChildTaint
    simp [h_ne_symm]
  · dsimp only
    unfold clearChildTaint
    simp [h_ne_symm]
  · dsimp only
    unfold clearChildTaint
    simp [h_ne]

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

/-- Actions on a compute slot lease: owner-verified renewal or stale/dead-PID reap. -/
inductive SlotLeaseAction where
  | renew (caller_cid new_exp_ns : Nat)
  | reapAndRegrant (new_owner new_pid now_ns ttl_ns : Nat) (pid_alive : Bool)
  deriving DecidableEq, Repr

/-- Small-step renewal and stale-PID/TTL reap transitions on a compute slot lease. -/
inductive SlotLeaseStep : SlotLeaseState → SlotLeaseAction → SlotLeaseState → Prop where
  | renew (st : SlotLeaseState) (caller_cid new_exp_ns : Nat)
      (h_owner : caller_cid = st.owner_cid) :
      SlotLeaseStep st (.renew caller_cid new_exp_ns)
        { st with expires_ns := max new_exp_ns st.expires_ns }
  | reap_and_regrant (st : SlotLeaseState) (new_owner new_pid now_ns ttl_ns : Nat) (pid_alive : Bool)
      (h_reap : leaseReapable st.expires_ns now_ns st.holder_pid pid_alive = true)
      (h_ttl : 0 < ttl_ns) :
      SlotLeaseStep st (.reapAndRegrant new_owner new_pid now_ns ttl_ns pid_alive)
        { owner_cid := new_owner
          holder_pid := new_pid
          expires_ns := now_ns + ttl_ns
          fencing_token := st.fencing_token + 1 }

/--
Theorem 6: Owner-Verified Monotonic Lease Renewal & Fencing-Safe Stale Reap.
Every same-owner `SlotLeaseStep.renew` preserves or extends `expires_ns` and keeps
`fencing_token` unchanged, foreign callers are rejected, and expired or dead-PID
leases permit `reap_and_regrant` with strictly advancing fencing token and positive TTL.
-/
theorem thm6_monotonic_lease_renewal_and_reap
    (st : SlotLeaseState)
    (new_exp new_owner new_pid now_ns ttl_ns : Nat)
    (pid_alive : Bool)
    (h_stale : st.expires_ns ≤ now_ns ∨ (st.holder_pid ≠ 0 ∧ pid_alive = false))
    (h_ttl : 0 < ttl_ns) :
    (∀ st' : SlotLeaseState,
      SlotLeaseStep st (.renew st.owner_cid new_exp) st' →
      st.expires_ns ≤ st'.expires_ns ∧ st'.fencing_token = st.fencing_token) ∧
    (∀ caller_cid : Nat, ∀ st' : SlotLeaseState,
      caller_cid ≠ st.owner_cid →
      ¬ SlotLeaseStep st (.renew caller_cid new_exp) st') ∧
    (∃ st_ren : SlotLeaseState,
      SlotLeaseStep st (.renew st.owner_cid new_exp) st_ren) ∧
    leaseReapable st.expires_ns now_ns st.holder_pid pid_alive = true ∧
    (∃ st_reap : SlotLeaseState,
      SlotLeaseStep st (.reapAndRegrant new_owner new_pid now_ns ttl_ns pid_alive) st_reap ∧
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
  refine ⟨?_, ?_, ?_, h_reap, ?_⟩
  · intro st' h_step
    cases h_step
    exact ⟨Nat.le_max_right _ _, rfl⟩
  · intro caller_cid st' h_ne h_step
    cases h_step
    omega
  · exact ⟨{ st with expires_ns := max new_exp st.expires_ns },
           SlotLeaseStep.renew st st.owner_cid new_exp rfl⟩
  · exact ⟨{ owner_cid := new_owner
             holder_pid := new_pid
             expires_ns := now_ns + ttl_ns
             fencing_token := st.fencing_token + 1 },
           SlotLeaseStep.reap_and_regrant st new_owner new_pid now_ns ttl_ns pid_alive h_reap h_ttl,
           rfl,
           by dsimp; omega,
           by dsimp; omega⟩

/-- Drain-priority child admission predicate blocking new child claims while drain waiters wait. -/
def childAdmittedQueued (st : SlotTreeState) (drain_waiters : Nat) : Bool :=
  childAdmitted st && decide (drain_waiters = 0)

/-- Queued-waiter depth-1 tree transitions enforcing drain-waiter child admission barrier. -/
inductive QueuedTreeStep (cfg : HealthThresholds) (drain_waiters : Nat) :
    SlotTreeState → TreeAction → SlotTreeState → Prop where
  | claim_child (st : SlotTreeState)
      (h_ok : childAdmittedQueued st drain_waiters = true) :
      QueuedTreeStep cfg drain_waiters st .claimChild
        { parent_state := .held
          active_children := st.active_children + 1
          fencing_token := st.fencing_token + 1 }
  | release_child (st : SlotTreeState) (smp : HealthSample)
      (h_pos : 0 < st.active_children)
      (h_not_drain : st.parent_state ≠ .exclusiveDrain) :
      QueuedTreeStep cfg drain_waiters st (.releaseChild smp)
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
      QueuedTreeStep cfg drain_waiters st .claimDrain
        { parent_state := .exclusiveDrain
          active_children := st.active_children
          fencing_token := st.fencing_token + 1 }
  | release_drain (st : SlotTreeState) (smp : HealthSample)
      (h_drain : st.parent_state = .exclusiveDrain) :
      QueuedTreeStep cfg drain_waiters st (.releaseDrain smp)
        { parent_state := evalReleaseHealth cfg smp
          active_children := st.active_children
          fencing_token := st.fencing_token + 1 }
  | clear_taint (st : SlotTreeState) (smp : HealthSample)
      (h_taint : st.parent_state = .taintedRecovery)
      (h_zero : st.active_children = 0)
      (h_clean : isHealthSampleClean cfg smp = true) :
      QueuedTreeStep cfg drain_waiters st (.clearTaint smp)
        { parent_state := .cleanFree
          active_children := 0
          fencing_token := st.fencing_token + 1 }

/-- Exact `n`-step execution sequence under `QueuedTreeStep`. -/
inductive QueuedTreeSteps (cfg : HealthThresholds) (drain_waiters : Nat) :
    Nat → SlotTreeState → SlotTreeState → Prop where
  | zero (st : SlotTreeState) : QueuedTreeSteps cfg drain_waiters 0 st st
  | succ {n : Nat} {s1 s2 s3 : SlotTreeState} {a : TreeAction}
      (h_step : QueuedTreeStep cfg drain_waiters s1 a s2)
      (h_rest : QueuedTreeSteps cfg drain_waiters n s2 s3) :
      QueuedTreeSteps cfg drain_waiters (n + 1) s1 s3

private theorem queuedDrain_reaches_zero
    (cfg : HealthThresholds) (drain_waiters : Nat) (smp : HealthSample)
    (h_clean : isHealthSampleClean cfg smp = true)
    (n : Nat) :
    ∀ st : SlotTreeState,
      st.active_children = n →
      (st.parent_state = .cleanFree ∨ st.parent_state = .held) →
      (n = 0 → st.parent_state = .cleanFree) →
      ∃ st' : SlotTreeState,
        QueuedTreeSteps cfg drain_waiters n st st' ∧
        st'.active_children = 0 ∧
        drainAdmitted st' = true := by
  induction n with
  | zero =>
    intro st h_n _ h_z
    have h_cf : st.parent_state = .cleanFree := h_z rfl
    refine ⟨st, QueuedTreeSteps.zero st, h_n, ?_⟩
    unfold drainAdmitted
    rw [h_cf, h_n]
    rfl
  | succ m ih =>
    intro st h_n h_p _
    have h_pos : 0 < st.active_children := by omega
    have h_nd : st.parent_state ≠ .exclusiveDrain := by
      rcases h_p with h_cf | h_h
      · rw [h_cf]; decide
      · rw [h_h]; decide
    have h_not_taint : st.parent_state ≠ .taintedRecovery := by
      rcases h_p with h_cf | h_h
      · rw [h_cf]; decide
      · rw [h_h]; decide
    let st1 : SlotTreeState :=
      { parent_state :=
          if st.parent_state = .taintedRecovery then
            .taintedRecovery
          else if isHealthSampleClean cfg smp then
            (if st.active_children - 1 = 0 then .cleanFree else .held)
          else
            .taintedRecovery
        active_children := st.active_children - 1
        fencing_token := st.fencing_token + 1 }
    have h_step : QueuedTreeStep cfg drain_waiters st (.releaseChild smp) st1 :=
      QueuedTreeStep.release_child st smp h_pos h_nd
    have h_n1 : st1.active_children = m := by dsimp [st1]; omega
    have h_p1_eq : st1.parent_state = (if m = 0 then .cleanFree else .held) := by
      have h_sub : st.active_children - 1 = m := by omega
      dsimp [st1]
      rw [if_neg h_not_taint, if_pos h_clean, h_sub]
    have h_p1 : st1.parent_state = .cleanFree ∨ st1.parent_state = .held := by
      rw [h_p1_eq]
      by_cases hm : m = 0
      · rw [if_pos hm]; exact Or.inl rfl
      · rw [if_neg hm]; exact Or.inr rfl
    have h_z1 : m = 0 → st1.parent_state = .cleanFree := by
      intro hm
      rw [h_p1_eq, if_pos hm]
    obtain ⟨st', h_steps, h_zero, h_da⟩ := ih st1 h_n1 h_p1 h_z1
    exact ⟨st', QueuedTreeSteps.succ h_step h_steps, h_zero, h_da⟩

/--
Theorem 6b: Hierarchical Wait-Queue Bounded Drain Liveness.
Whenever `0 < drain_waiters`, new child claims are blocked (`childAdmittedQueued = false`),
no `QueuedTreeStep` increases `active_children`, and after exactly `st.active_children`
clean child releases the parent reaches `active_children = 0` with `drainAdmitted = true`.
-/
theorem thm6b_hierarchical_wait_queue_bounded_drain_liveness
    (cfg : HealthThresholds) (st : SlotTreeState) (smp : HealthSample)
    (drain_waiters : Nat)
    (h_wait : 0 < drain_waiters)
    (h_clean : isHealthSampleClean cfg smp = true)
    (h_parent : st.parent_state = .cleanFree ∨ st.parent_state = .held)
    (h_zero_clean : st.active_children = 0 → st.parent_state = .cleanFree) :
    childAdmittedQueued st drain_waiters = false ∧
    (∀ a st', QueuedTreeStep cfg drain_waiters st a st' → st'.active_children ≤ st.active_children) ∧
    (∃ st' : SlotTreeState,
      QueuedTreeSteps cfg drain_waiters st.active_children st st' ∧
      st'.active_children = 0 ∧
      drainAdmitted st' = true) := by
  have h_dw_false : decide (drain_waiters = 0) = false := decide_eq_false (by omega)
  have h_block : childAdmittedQueued st drain_waiters = false := by
    unfold childAdmittedQueued
    rw [h_dw_false, Bool.and_false]
  refine ⟨h_block, ?_, queuedDrain_reaches_zero cfg drain_waiters smp h_clean st.active_children st rfl h_parent h_zero_clean⟩
  intro a st' h_step
  cases h_step with
  | claim_child h_ok =>
    rw [h_block] at h_ok
    cases h_ok
  | release_child _ _ _ =>
    dsimp only
    omega
  | claim_drain _ =>
    exact Nat.le_refl _
  | release_drain _ _ =>
    exact Nat.le_refl _
  | clear_taint _ _ _ _ =>
    exact Nat.zero_le _

/-! ### Arbitrary-Cardinality Non-Angelic Forest Drain Liveness & Hung-Child Impossibility -/

/-- Parent slot mode for arbitrary-width forest drain and coupled product composition. -/
inductive ParentMode where
  | clean_free
  | shared_parent
  | tainted_recovery
  | exclusive_drain
  deriving DecidableEq, Repr

/-- Arbitrary-width depth-1 child slot mode with per-child bounded CAS conflict counter (`rem_cas`). -/
inductive ChildMode where
  | clean_free
  | held (expires_ns : Nat)
  | pending_taint (rem_cas : Nat)
  | tainted_recovery
  deriving DecidableEq, Repr

/-- Arbitrary-cardinality depth-1 slot forest state for non-angelic drain liveness. -/
structure DrainForestState where
  r_cas : Nat
  clock_ns : Nat
  parent : ParentMode
  parent_direct_taint : Bool
  children : List ChildMode
  deriving DecidableEq, Repr

def childWeight (r_cas : Nat) : ChildMode → Nat
  | .clean_free => 0
  | .tainted_recovery => 1
  | .pending_taint rem => 3 + rem
  | .held _ => 4 + r_cas

def forestChildrenWeight (r_cas : Nat) : List ChildMode → Nat
  | [] => 0
  | c :: cs => childWeight r_cas c + forestChildrenWeight r_cas cs

def AllClean (cs : List ChildMode) : Prop :=
  ∀ c ∈ cs, c = ChildMode.clean_free

def ChildrenCasBounded (r_cas : Nat) (cs : List ChildMode) : Prop :=
  ∀ rem, ChildMode.pending_taint rem ∈ cs → rem ≤ r_cas

def HasHeld (cs : List ChildMode) : Prop :=
  ∃ exp, ChildMode.held exp ∈ cs

def HasTaintedOrPending (cs : List ChildMode) : Prop :=
  (ChildMode.tainted_recovery ∈ cs) ∨ (∃ rem, ChildMode.pending_taint rem ∈ cs)

def ForestSafeInv (st : DrainForestState) : Prop :=
  (st.parent = .exclusive_drain → AllClean st.children ∧ st.parent_direct_taint = false) ∧
  (st.parent = .tainted_recovery → st.parent_direct_taint = true) ∧
  ChildrenCasBounded st.r_cas st.children ∧
  (HasTaintedOrPending st.children → st.parent ≠ .exclusive_drain) ∧
  (HasHeld st.children → st.parent ≠ .exclusive_drain)

/-- Well-founded drain ranking function (`<= (r_cas + 4) * children.length + 2`). -/
def drainRank (st : DrainForestState) : Nat :=
  forestChildrenWeight st.r_cas st.children +
  (if st.parent_direct_taint then 1 else 0) +
  (if st.parent = .exclusive_drain then 0 else 1)

def setAt (cs : List ChildMode) (idx : Nat) (val : ChildMode) : List ChildMode :=
  match cs, idx with
  | [], _ => []
  | _ :: tl, 0 => val :: tl
  | hd :: tl, n + 1 => hd :: setAt tl n val

theorem mem_setAt_cases {cs : List ChildMode} {idx : Nat} {val x : ChildMode}
    (h : x ∈ setAt cs idx val) :
    x = val ∨ x ∈ cs := by
  induction cs generalizing idx with
  | nil => simp [setAt] at h
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp [setAt] at h
      rcases h with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem hd ht)
    | succ n =>
      simp [setAt] at h
      rcases h with rfl | ht
      · exact Or.inr List.mem_cons_self
      · rcases ih ht with rfl | h_in
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem hd h_in)

private theorem weight_setAt_drop {r_cas d : Nat} {cs : List ChildMode} {idx : Nat}
    {old new_v : ChildMode}
    (h_get : cs[idx]? = some old)
    (h_drop : childWeight r_cas new_v + d ≤ childWeight r_cas old) :
    forestChildrenWeight r_cas (setAt cs idx new_v) + d ≤ forestChildrenWeight r_cas cs := by
  induction cs generalizing idx with
  | nil => simp at h_get
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp at h_get
      subst h_get
      simp [setAt, forestChildrenWeight]
      omega
    | succ n =>
      simp at h_get
      simp [setAt, forestChildrenWeight]
      have hsub := ih h_get
      omega

private theorem weight_setAt_lt {r_cas : Nat} {cs : List ChildMode} {idx : Nat} {old new_v : ChildMode}
    (h_get : cs[idx]? = some old)
    (h_lt : childWeight r_cas new_v < childWeight r_cas old) :
    forestChildrenWeight r_cas (setAt cs idx new_v) < forestChildrenWeight r_cas cs := by
  have hd := weight_setAt_drop (r_cas := r_cas) (d := 1) (new_v := new_v) h_get (by omega)
  omega

private theorem getElem?_setAt_ne {cs : List ChildMode} {i j : Nat} {val : ChildMode}
    (hne : i ≠ j) :
    (setAt cs i val)[j]? = cs[j]? := by
  induction cs generalizing i j with
  | nil => simp [setAt]
  | cons hd tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ m => simp [setAt]
    | succ n =>
      cases j with
      | zero => simp [setAt]
      | succ m =>
        simp [setAt]
        exact ih (by omega)

/-- Non-angelic safe drain progress relation (mandatory TTL expiry + per-child bounded CAS + parent taint barrier). -/
inductive FairDrainStep : DrainForestState → DrainForestState → Prop where
  | reap_expired_child (st : DrainForestState) (idx exp : Nat)
      (h_not_drain : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.held exp))
      (h_expired : exp ≤ st.clock_ns) :
      FairDrainStep st { st with children := setAt st.children idx (.pending_taint st.r_cas) }
  | reconcile_cas_conflict (st : DrainForestState) (idx rem : Nat)
      (h_not_drain : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.pending_taint rem))
      (h_pos : 0 < rem) :
      FairDrainStep st { st with children := setAt st.children idx (.pending_taint (rem - 1)) }
  | reconcile_pending_child (st : DrainForestState) (idx rem : Nat)
      (h_not_drain : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.pending_taint rem)) :
      FairDrainStep st {
        st with
        parent := .tainted_recovery
        parent_direct_taint := true
        children := setAt st.children idx .tainted_recovery
      }
  | recover_tainted_child (st : DrainForestState) (idx : Nat)
      (h_not_drain : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some .tainted_recovery) :
      FairDrainStep st { st with children := setAt st.children idx .clean_free }
  | clear_parent_taint (st : DrainForestState)
      (h_not_drain : st.parent ≠ .exclusive_drain)
      (h_direct : st.parent_direct_taint = true)
      (h_all_clean : AllClean st.children) :
      FairDrainStep st { st with parent := .clean_free, parent_direct_taint := false }
  | admit_exclusive_drain (st : DrainForestState)
      (h_not_drain : st.parent ≠ .exclusive_drain)
      (h_not_tainted : st.parent ≠ .tainted_recovery)
      (h_all_clean : AllClean st.children)
      (h_no_direct : st.parent_direct_taint = false) :
      FairDrainStep st { st with parent := .exclusive_drain }

inductive FairDrainRun : Nat → DrainForestState → DrainForestState → Prop where
  | refl (st : DrainForestState) : FairDrainRun 0 st st
  | step {k : Nat} {s0 s1 s2 : DrainForestState} :
      FairDrainStep s0 s1 → FairDrainRun k s1 s2 → FairDrainRun (k + 1) s0 s2

private theorem fair_drain_step_safe_and_rank
    (st st' : DrainForestState) (h_inv : ForestSafeInv st) (h_step : FairDrainStep st st') :
    ForestSafeInv st' ∧ drainRank st' < drainRank st := by
  rcases h_inv with ⟨_, h_tr_dir, h_cas_b, _, _⟩
  cases h_step with
  | reap_expired_child idx exp h_nd h_get _ =>
    have h_cb' : ChildrenCasBounded st.r_cas (setAt st.children idx (.pending_taint st.r_cas)) := by
      intro rem hm
      rcases mem_setAt_cases hm with heq | hin
      · cases heq; exact Nat.le_refl _
      · exact h_cas_b rem hin
    refine ⟨⟨fun h => False.elim (h_nd h), h_tr_dir, h_cb', fun _ => h_nd, fun _ => h_nd⟩, ?_⟩
    unfold drainRank; dsimp
    have hw := weight_setAt_lt (r_cas := st.r_cas) (new_v := .pending_taint st.r_cas) h_get (by simp [childWeight])
    omega
  | reconcile_cas_conflict idx rem h_nd h_get h_pos =>
    have h_rem_le : rem ≤ st.r_cas := h_cas_b rem (List.mem_of_getElem? h_get)
    have h_cb' : ChildrenCasBounded st.r_cas (setAt st.children idx (.pending_taint (rem - 1))) := by
      intro r2 hm
      rcases mem_setAt_cases hm with heq | hin
      · cases heq; omega
      · exact h_cas_b r2 hin
    refine ⟨⟨fun h => False.elim (h_nd h), h_tr_dir, h_cb', fun _ => h_nd, fun _ => h_nd⟩, ?_⟩
    unfold drainRank; dsimp
    have hw := weight_setAt_lt (r_cas := st.r_cas) (new_v := .pending_taint (rem - 1)) h_get (by simp [childWeight]; omega)
    omega
  | reconcile_pending_child idx rem h_nd h_get =>
    have h_tr_nd : ParentMode.tainted_recovery ≠ .exclusive_drain := by decide
    have h_cb' : ChildrenCasBounded st.r_cas (setAt st.children idx .tainted_recovery) := by
      intro r2 hm
      rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_cas_b r2 hin
    refine ⟨⟨fun h => False.elim (h_tr_nd h), fun _ => rfl, h_cb', fun _ => h_tr_nd, fun _ => h_tr_nd⟩, ?_⟩
    unfold drainRank; dsimp
    have hw := weight_setAt_drop (r_cas := st.r_cas) (d := 2) (new_v := .tainted_recovery) h_get (by simp [childWeight])
    simp [h_nd]
    cases st.parent_direct_taint <;> simp <;> omega
  | recover_tainted_child idx h_nd h_get =>
    have h_cb' : ChildrenCasBounded st.r_cas (setAt st.children idx .clean_free) := by
      intro r2 hm
      rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_cas_b r2 hin
    refine ⟨⟨fun h => False.elim (h_nd h), h_tr_dir, h_cb', fun _ => h_nd, fun _ => h_nd⟩, ?_⟩
    unfold drainRank; dsimp
    have hw := weight_setAt_lt (r_cas := st.r_cas) (new_v := .clean_free) h_get (by simp [childWeight])
    omega
  | clear_parent_taint h_nd h_direct _ =>
    have h_cf_nd : ParentMode.clean_free ≠ .exclusive_drain := by decide
    refine ⟨⟨fun h => False.elim (h_cf_nd h), (fun h => by cases h), h_cas_b, fun _ => h_cf_nd, fun _ => h_cf_nd⟩, ?_⟩
    unfold drainRank; dsimp; simp [h_nd, h_direct]
  | admit_exclusive_drain h_nd _ h_all_clean h_no_direct =>
    constructor
    · refine ⟨fun _ => ⟨h_all_clean, h_no_direct⟩, (fun h => by cases h), h_cas_b, ?_, ?_⟩
      · intro htp
        rcases htp with ht | ⟨rem, hp⟩
        · exact False.elim (by have hc := h_all_clean _ ht; cases hc)
        · exact False.elim (by have hc := h_all_clean _ hp; cases hc)
      · intro hh
        rcases hh with ⟨exp, hmem⟩
        exact False.elim (by have hc := h_all_clean _ hmem; cases hc)
    · unfold drainRank; dsimp; simp [h_nd]

private theorem fair_drain_run_length_bounded {k : Nat} {s0 s1 : DrainForestState}
    (h_run : FairDrainRun k s0 s1) (h_inv : ForestSafeInv s0) :
    k ≤ drainRank s0 ∧ ForestSafeInv s1 := by
  induction h_run with
  | refl _ => exact ⟨Nat.zero_le _, h_inv⟩
  | step hs _ ih =>
    have h1 := fair_drain_step_safe_and_rank _ _ h_inv hs
    have h2 := ih h1.1
    exact ⟨by omega, h2.2⟩

private theorem find_nonclean_idx (cs : List ChildMode) :
    AllClean cs ∨ ∃ (idx : Nat) (c : ChildMode), cs[idx]? = some c ∧ c ≠ ChildMode.clean_free := by
  induction cs with
  | nil => exact Or.inl (fun _ h => by cases h)
  | cons hd tl ih =>
    cases hd with
    | clean_free =>
      rcases ih with h_all | ⟨idx, c, h_get, h_ne⟩
      · exact Or.inl (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h_in
          · rfl
          · exact h_all x h_in)
      · exact Or.inr ⟨idx + 1, c, h_get, h_ne⟩
    | held exp => exact Or.inr ⟨0, ChildMode.held exp, rfl, by intro h; cases h⟩
    | pending_taint rem => exact Or.inr ⟨0, ChildMode.pending_taint rem, rfl, by intro h; cases h⟩
    | tainted_recovery => exact Or.inr ⟨0, ChildMode.tainted_recovery, rfl, by decide⟩

private theorem drain_reaches_exclusive_by_rank :
    ∀ (bound : Nat) (st : DrainForestState),
      drainRank st ≤ bound →
      ForestSafeInv st →
      (∀ exp, ChildMode.held exp ∈ st.children → exp ≤ st.clock_ns) →
      ∃ k ≤ bound, ∃ st_end : DrainForestState,
        FairDrainRun k st st_end ∧
        ForestSafeInv st_end ∧
        st_end.parent = .exclusive_drain := by
  intro bound
  induction bound with
  | zero =>
    intro st h_le h_inv _
    have h_is_drain : st.parent = .exclusive_drain := by
      unfold drainRank at h_le
      by_cases hp : st.parent = .exclusive_drain
      · exact hp
      · simp [hp] at h_le
    exact ⟨0, Nat.le_refl 0, st, FairDrainRun.refl st, h_inv, h_is_drain⟩
  | succ b ih =>
    intro st h_le h_inv h_all_exp
    by_cases hp : st.parent = .exclusive_drain
    · exact ⟨0, Nat.zero_le _, st, FairDrainRun.refl st, h_inv, hp⟩
    · rcases find_nonclean_idx st.children with h_clean | ⟨idx, c, h_get, h_ne⟩
      · by_cases h_dir : st.parent_direct_taint = true
        · have h_step := FairDrainStep.clear_parent_taint st hp h_dir h_clean
          have h_res := fair_drain_step_safe_and_rank _ _ h_inv h_step
          rcases ih _ (by omega) h_res.1 h_all_exp with ⟨k, hk, st_end, hrun, hinv_e, hpar_e⟩
          exact ⟨k + 1, by omega, st_end, FairDrainRun.step h_step hrun, hinv_e, hpar_e⟩
        · have h_dir_f : st.parent_direct_taint = false := by
            cases hdt : st.parent_direct_taint
            · rfl
            · exact False.elim (h_dir hdt)
          have h_not_tainted : st.parent ≠ .tainted_recovery := by
            intro ht; have hd := h_inv.2.1 ht; rw [h_dir_f] at hd; cases hd
          have h_step := FairDrainStep.admit_exclusive_drain st hp h_not_tainted h_clean h_dir_f
          have h_res := fair_drain_step_safe_and_rank _ _ h_inv h_step
          exact ⟨1, by omega, _, FairDrainRun.step h_step (FairDrainRun.refl _), h_res.1, rfl⟩
      · cases c with
        | clean_free => exact False.elim (h_ne rfl)
        | held exp =>
          have h_le_clk : exp ≤ st.clock_ns := h_all_exp exp (List.mem_of_getElem? h_get)
          have h_step := FairDrainStep.reap_expired_child st idx exp hp h_get h_le_clk
          have h_res := fair_drain_step_safe_and_rank _ _ h_inv h_step
          have h_exp' : ∀ e2, ChildMode.held e2 ∈ setAt st.children idx (.pending_taint st.r_cas) → e2 ≤ st.clock_ns := by
            intro e2 hm2; rcases mem_setAt_cases hm2 with heq | hin
            · cases heq
            · exact h_all_exp e2 hin
          rcases ih _ (by omega) h_res.1 h_exp' with ⟨k, hk, st_end, hrun, hinv_e, hpar_e⟩
          exact ⟨k + 1, by omega, st_end, FairDrainRun.step h_step hrun, hinv_e, hpar_e⟩
        | pending_taint rem =>
          by_cases hpos : 0 < rem
          · have h_step := FairDrainStep.reconcile_cas_conflict st idx rem hp h_get hpos
            have h_res := fair_drain_step_safe_and_rank _ _ h_inv h_step
            have h_exp' : ∀ e2, ChildMode.held e2 ∈ setAt st.children idx (.pending_taint (rem - 1)) → e2 ≤ st.clock_ns := by
              intro e2 hm2; rcases mem_setAt_cases hm2 with heq | hin
              · cases heq
              · exact h_all_exp e2 hin
            rcases ih _ (by omega) h_res.1 h_exp' with ⟨k, hk, st_end, hrun, hinv_e, hpar_e⟩
            exact ⟨k + 1, by omega, st_end, FairDrainRun.step h_step hrun, hinv_e, hpar_e⟩
          · have h_step := FairDrainStep.reconcile_pending_child st idx rem hp h_get
            have h_res := fair_drain_step_safe_and_rank _ _ h_inv h_step
            have h_exp' : ∀ e2, ChildMode.held e2 ∈ setAt st.children idx .tainted_recovery → e2 ≤ st.clock_ns := by
              intro e2 hm2; rcases mem_setAt_cases hm2 with heq | hin
              · cases heq
              · exact h_all_exp e2 hin
            rcases ih _ (by omega) h_res.1 h_exp' with ⟨k, hk, st_end, hrun, hinv_e, hpar_e⟩
            exact ⟨k + 1, by omega, st_end, FairDrainRun.step h_step hrun, hinv_e, hpar_e⟩
        | tainted_recovery =>
          have h_step := FairDrainStep.recover_tainted_child st idx hp h_get
          have h_res := fair_drain_step_safe_and_rank _ _ h_inv h_step
          have h_exp' : ∀ e2, ChildMode.held e2 ∈ setAt st.children idx .clean_free → e2 ≤ st.clock_ns := by
            intro e2 hm2; rcases mem_setAt_cases hm2 with heq | hin
            · cases heq
            · exact h_all_exp e2 hin
          rcases ih _ (by omega) h_res.1 h_exp' with ⟨k, hk, st_end, hrun, hinv_e, hpar_e⟩
          exact ⟨k + 1, by omega, st_end, FairDrainRun.step h_step hrun, hinv_e, hpar_e⟩

private theorem fair_drain_run_preserves_expired {k : Nat} {s0 s1 : DrainForestState}
    (h_run : FairDrainRun k s0 s1)
    (h_exp : ∀ exp, ChildMode.held exp ∈ s0.children → exp ≤ s0.clock_ns) :
    ∀ exp, ChildMode.held exp ∈ s1.children → exp ≤ s1.clock_ns := by
  induction h_run with
  | refl _ => exact h_exp
  | step hs _ ih =>
    apply ih
    intro exp hm
    cases hs with
    | reap_expired_child _ _ _ _ _ =>
      rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_exp exp hin
    | reconcile_cas_conflict _ _ _ _ _ =>
      rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_exp exp hin
    | reconcile_pending_child _ _ _ _ =>
      rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_exp exp hin
    | recover_tainted_child _ _ _ =>
      rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_exp exp hin
    | clear_parent_taint _ _ _ => exact h_exp exp hm
    | admit_exclusive_drain _ _ _ _ => exact h_exp exp hm

private theorem fair_drain_terminal_is_exclusive
    (st : DrainForestState) (h_inv : ForestSafeInv st)
    (h_exp : ∀ exp, ChildMode.held exp ∈ st.children → exp ≤ st.clock_ns)
    (h_term : ∀ st'', ¬ FairDrainStep st st'') :
    st.parent = .exclusive_drain := by
  by_cases hp : st.parent = .exclusive_drain
  · exact hp
  · rcases find_nonclean_idx st.children with h_clean | ⟨idx, c, h_get, h_ne⟩
    · by_cases h_dir : st.parent_direct_taint = true
      · exact False.elim (h_term _ (FairDrainStep.clear_parent_taint st hp h_dir h_clean))
      · have h_dir_f : st.parent_direct_taint = false := by
          cases hdt : st.parent_direct_taint
          · rfl
          · exact False.elim (h_dir hdt)
        have h_nt : st.parent ≠ .tainted_recovery := by
          intro ht; have hd := h_inv.2.1 ht; rw [h_dir_f] at hd; cases hd
        exact False.elim (h_term _ (FairDrainStep.admit_exclusive_drain st hp h_nt h_clean h_dir_f))
    · cases c with
      | clean_free => exact False.elim (h_ne rfl)
      | held exp =>
        exact False.elim (h_term _ (FairDrainStep.reap_expired_child st idx exp hp h_get
          (h_exp exp (List.mem_of_getElem? h_get))))
      | pending_taint rem =>
        exact False.elim (h_term _ (FairDrainStep.reconcile_pending_child st idx rem hp h_get))
      | tainted_recovery =>
        exact False.elim (h_term _ (FairDrainStep.recover_tainted_child st idx hp h_get))

/--
Theorem 6c (Non-Angelic Arbitrary-Forest Drain Liveness under TTL Expiry & Bounded CAS):
Across an arbitrary-width child forest `st.children : List ChildMode` with per-child CAS budget `r_cas`:
1. Every `FairDrainStep` preserves `ForestSafeInv` and strictly decreases `drainRank`.
2. Universal termination: no fair run from `st` exceeds `drainRank st` steps.
3. Universal non-angelic terminal soundness: every maximal (deadlock-terminal) fair run from `st`
   ends at `st_end.parent = .exclusive_drain` (zero premature deadlocks).
4. Constructive bounded convergence to `parent = .exclusive_drain` in `<= drainRank st` steps
   once held children satisfy TTL expiry `exp <= st.clock_ns`.
-/
theorem thm6c_nonangelic_forest_drain_liveness
    (st : DrainForestState)
    (h_inv : ForestSafeInv st)
    (h_all_expired : ∀ exp, ChildMode.held exp ∈ st.children → exp ≤ st.clock_ns) :
    (∀ st', FairDrainStep st st' → ForestSafeInv st' ∧ drainRank st' < drainRank st) ∧
    (∀ k st', FairDrainRun k st st' → k ≤ drainRank st ∧ ForestSafeInv st') ∧
    (∀ k st_end, FairDrainRun k st st_end → (∀ st'', ¬ FairDrainStep st_end st'') →
      st_end.parent = .exclusive_drain) ∧
    (∃ k ≤ drainRank st, ∃ st_end : DrainForestState,
      FairDrainRun k st st_end ∧
      ForestSafeInv st_end ∧
      st_end.parent = .exclusive_drain) := by
  exact ⟨
    fun st' hst => fair_drain_step_safe_and_rank st st' h_inv hst,
    fun _ _ hrun => fair_drain_run_length_bounded hrun h_inv,
    fun _ st_end hrun hterm =>
      fair_drain_terminal_is_exclusive st_end
        (fair_drain_run_length_bounded hrun h_inv).2
        (fair_drain_run_preserves_expired hrun h_all_expired)
        hterm,
    drain_reaches_exclusive_by_rank (drainRank st) st (Nat.le_refl _) h_inv h_all_expired
  ⟩

/-- Peer-active hung-child transition relation: all healthy peer children `j != hung_idx` make full progress while `hung_idx` stays frozen. -/
inductive HungChildPeerStep (hung_idx : Nat) : DrainForestState → DrainForestState → Prop where
  | noop_wait (st : DrainForestState) : HungChildPeerStep hung_idx st st
  | peer_reap (st : DrainForestState) (idx exp : Nat)
      (h_ne_hung : idx ≠ hung_idx)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.held exp))
      (h_exp : exp ≤ st.clock_ns) :
      HungChildPeerStep hung_idx st { st with children := setAt st.children idx (.pending_taint st.r_cas) }
  | peer_reconcile (st : DrainForestState) (idx rem : Nat)
      (h_ne_hung : idx ≠ hung_idx)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.pending_taint rem)) :
      HungChildPeerStep hung_idx st {
        st with
        parent := .tainted_recovery
        parent_direct_taint := true
        children := setAt st.children idx .tainted_recovery
      }
  | peer_recover (st : DrainForestState) (idx : Nat)
      (h_ne_hung : idx ≠ hung_idx)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some .tainted_recovery) :
      HungChildPeerStep hung_idx st { st with children := setAt st.children idx .clean_free }
  | admit_if_clean (st : DrainForestState)
      (h_not_tainted : st.parent ≠ .tainted_recovery)
      (h_all_clean : AllClean st.children)
      (h_no_direct : st.parent_direct_taint = false) :
      HungChildPeerStep hung_idx st { st with parent := .exclusive_drain }

inductive HungChildPeerStar (hung_idx : Nat) : DrainForestState → DrainForestState → Prop where
  | refl (st : DrainForestState) : HungChildPeerStar hung_idx st st
  | step {a b c : DrainForestState} :
      HungChildPeerStep hung_idx a b → HungChildPeerStar hung_idx b c → HungChildPeerStar hung_idx a c

private theorem hung_peer_blocks_drain {hung_idx : Nat} {a b : DrainForestState}
    (h_star : HungChildPeerStar hung_idx a b)
    (h_inv : ForestSafeInv a)
    (h_hung : ∃ c, a.children[hung_idx]? = some c ∧ c ≠ ChildMode.clean_free) :
    b.parent ≠ .exclusive_drain := by
  induction h_star with
  | refl st =>
    intro h_dr
    rcases h_inv.1 h_dr with ⟨h_all, _⟩
    rcases h_hung with ⟨c, hget, hne⟩
    exact hne (h_all c (List.mem_of_getElem? hget))
  | @step s0 _ _ hs _ ih =>
    rcases h_hung with ⟨c, hget, hne⟩
    cases hs with
    | noop_wait => exact ih h_inv ⟨c, hget, hne⟩
    | peer_reap idx exp h_ne h_nd h_g _ =>
      have hget' : (setAt s0.children idx (.pending_taint s0.r_cas))[hung_idx]? = some c := by
        rw [getElem?_setAt_ne h_ne]; exact hget
      have h_cb' : ChildrenCasBounded s0.r_cas (setAt s0.children idx (.pending_taint s0.r_cas)) := by
        intro r hm; rcases mem_setAt_cases hm with heq | hin
        · cases heq; exact Nat.le_refl _
        · exact h_inv.2.2.1 r hin
      exact ih ⟨fun h => False.elim (h_nd h), h_inv.2.1, h_cb', fun _ => h_nd, fun _ => h_nd⟩ ⟨c, hget', hne⟩
    | peer_reconcile idx rem h_ne _ _ =>
      have hget' : (setAt s0.children idx .tainted_recovery)[hung_idx]? = some c := by
        rw [getElem?_setAt_ne h_ne]; exact hget
      have h_tr_nd : ParentMode.tainted_recovery ≠ .exclusive_drain := by decide
      have h_cb' : ChildrenCasBounded s0.r_cas (setAt s0.children idx .tainted_recovery) := by
        intro r hm; rcases mem_setAt_cases hm with heq | hin
        · cases heq
        · exact h_inv.2.2.1 r hin
      exact ih ⟨fun h => False.elim (h_tr_nd h), fun _ => rfl, h_cb', fun _ => h_tr_nd, fun _ => h_tr_nd⟩ ⟨c, hget', hne⟩
    | peer_recover idx h_ne h_nd _ =>
      have hget' : (setAt s0.children idx .clean_free)[hung_idx]? = some c := by
        rw [getElem?_setAt_ne h_ne]; exact hget
      have h_cb' : ChildrenCasBounded s0.r_cas (setAt s0.children idx .clean_free) := by
        intro r hm; rcases mem_setAt_cases hm with heq | hin
        · cases heq
        · exact h_inv.2.2.1 r hin
      exact ih ⟨fun h => False.elim (h_nd h), h_inv.2.1, h_cb', fun _ => h_nd, fun _ => h_nd⟩ ⟨c, hget', hne⟩
    | admit_if_clean _ h_all _ =>
      exact False.elim (hne (h_all c (List.mem_of_getElem? hget)))

/--
Theorem 6d (Peer-Active Hung-Child & Unreconciled-Taint Drain Impossibility):
Even when every healthy peer child `j != hung_idx` makes full progress, a persistently
held, pending-taint, or tainted-recovery child at `hung_idx` renders `.exclusive_drain`
unreachable across all multi-step traces `HungChildPeerStar hung_idx st0 st'`.
-/
theorem thm6d_hung_child_impossibility
    (st0 : DrainForestState) (hung_idx : Nat)
    (h_inv0 : ForestSafeInv st0) :
    ((∃ exp, st0.children[hung_idx]? = some (.held exp)) →
      ∀ st', HungChildPeerStar hung_idx st0 st' → st'.parent ≠ .exclusive_drain) ∧
    (((∃ rem, st0.children[hung_idx]? = some (.pending_taint rem)) ∨
      st0.children[hung_idx]? = some .tainted_recovery) →
      ∀ st', HungChildPeerStar hung_idx st0 st' → st'.parent ≠ .exclusive_drain) := by
  constructor
  · rintro ⟨exp, hget⟩ st' hstar
    exact hung_peer_blocks_drain hstar h_inv0 ⟨.held exp, hget, by intro h; cases h⟩
  · intro htp st' hstar
    rcases htp with ⟨rem, hp⟩ | ht
    · exact hung_peer_blocks_drain hstar h_inv0 ⟨.pending_taint rem, hp, by intro h; cases h⟩
    · exact hung_peer_blocks_drain hstar h_inv0 ⟨.tainted_recovery, ht, by decide⟩

end ConvMeshSpec
