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

end ConvMeshSpec
