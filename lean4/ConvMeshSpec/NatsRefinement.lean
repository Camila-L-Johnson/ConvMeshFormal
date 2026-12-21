/-
ConvMeshSpec/NatsRefinement.lean
================================
Module 4 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Models NATS JetStream KV multi-key compare-and-swap (CAS) hierarchical slot
transitions with deferred parent-taint reconciliation, proves stuttered
simulation refinement onto atomic `TreeStep`, and enforces fail-closed
partition fallback admission.
-/

import ConvMeshSpec.HierarchicalSlotsAndHealth

namespace ConvMeshSpec

/-- Concrete NATS KV multi-key slot hierarchy state with deferred parent-taint flag. -/
structure NatsTreeState where
  parent_state : SlotHealthState
  active_children : Nat
  pending_taint : Bool
  fencing_token : Nat
  deriving DecidableEq, Repr

def NatsTreeState.init : NatsTreeState :=
  { parent_state := .cleanFree
    active_children := 0
    pending_taint := false
    fencing_token := 0 }

/-- Abstraction map projecting NATS multi-key state onto atomic `SlotTreeState`. -/
def absNats (ns : NatsTreeState) : SlotTreeState :=
  { parent_state :=
      match ns.pending_taint with
      | true => .taintedRecovery
      | false => ns.parent_state
    active_children := ns.active_children
    fencing_token := ns.fencing_token }

/-- Concrete NATS multi-key consistency invariant for exclusive drain exclusion. -/
def NatsTreeInv (ns : NatsTreeState) : Prop :=
  ns.parent_state = .exclusiveDrain → ns.active_children = 0 ∧ ns.pending_taint = false

/-- Partition fallback gate: denies local SQLite fallback on cross-node, hierarchical,
    health-gated, or merge-queue slots unless explicit override opt-in is enabled. -/
def natsPartitionFallbackAllowed
    (is_local_node is_hierarchical is_health_gated is_merge_queue allow_unsafe : Bool) : Bool :=
  allow_unsafe ||
  (is_local_node && !is_hierarchical && !is_health_gated && !is_merge_queue)

/-- Concrete NATS multi-key CAS actions including deferred parent-taint reconciliation. -/
inductive NatsAction where
  | claimChild
  | releaseChildAtomic (smp : HealthSample)
  | releaseChildDeferredTaint (smp : HealthSample)
  | reconcilePendingTaint
  | claimDrain
  | releaseDrain (smp : HealthSample)
  | clearTaint (smp : HealthSample)
  deriving DecidableEq, Repr

/-- Small-step operational semantics of NATS KV multi-key CAS hierarchical slot transitions. -/
inductive NatsStep (cfg : HealthThresholds) :
    NatsTreeState → NatsAction → NatsTreeState → Prop where
  | claim_child (ns : NatsTreeState)
      (h_ok : childAdmitted (absNats ns) = true) :
      NatsStep cfg ns .claimChild
        { parent_state := .held
          active_children := ns.active_children + 1
          pending_taint := false
          fencing_token := ns.fencing_token + 1 }
  | release_child_atomic (ns : NatsTreeState) (smp : HealthSample)
      (h_pos : 0 < ns.active_children)
      (h_nd : ns.parent_state ≠ .exclusiveDrain) :
      NatsStep cfg ns (.releaseChildAtomic smp)
        { parent_state :=
            if (absNats ns).parent_state = .taintedRecovery then
              .taintedRecovery
            else if isHealthSampleClean cfg smp then
              (if ns.active_children - 1 = 0 then .cleanFree else .held)
            else
              .taintedRecovery
          active_children := ns.active_children - 1
          pending_taint := false
          fencing_token := ns.fencing_token + 1 }
  | release_child_deferred_taint (ns : NatsTreeState) (smp : HealthSample)
      (h_pos : 0 < ns.active_children)
      (h_nd : ns.parent_state ≠ .exclusiveDrain)
      (h_dirty : isHealthSampleClean cfg smp = false) :
      NatsStep cfg ns (.releaseChildDeferredTaint smp)
        { parent_state := ns.parent_state
          active_children := ns.active_children - 1
          pending_taint := true
          fencing_token := ns.fencing_token + 1 }
  | reconcile_pending_taint (ns : NatsTreeState)
      (h_pend : ns.pending_taint = true) :
      NatsStep cfg ns .reconcilePendingTaint
        { parent_state := .taintedRecovery
          active_children := ns.active_children
          pending_taint := false
          fencing_token := ns.fencing_token }
  | claim_drain (ns : NatsTreeState)
      (h_ok : drainAdmitted (absNats ns) = true) :
      NatsStep cfg ns .claimDrain
        { parent_state := .exclusiveDrain
          active_children := ns.active_children
          pending_taint := false
          fencing_token := ns.fencing_token + 1 }
  | release_drain (ns : NatsTreeState) (smp : HealthSample)
      (h_drain : ns.parent_state = .exclusiveDrain) :
      NatsStep cfg ns (.releaseDrain smp)
        { parent_state := evalReleaseHealth cfg smp
          active_children := ns.active_children
          pending_taint := false
          fencing_token := ns.fencing_token + 1 }
  | clear_taint (ns : NatsTreeState) (smp : HealthSample)
      (h_taint : ns.parent_state = .taintedRecovery)
      (h_no_pend : ns.pending_taint = false)
      (h_zero : ns.active_children = 0)
      (h_clean : isHealthSampleClean cfg smp = true) :
      NatsStep cfg ns (.clearTaint smp)
        { parent_state := .cleanFree
          active_children := 0
          pending_taint := false
          fencing_token := ns.fencing_token + 1 }

/--
Theorem 12: NATS Multi-Key CAS Refinement onto Atomic Slot Tree & Partition Safety.
Every `NatsStep` preserves `NatsTreeInv` and either stutters under `absNats` or
refines a valid `TreeStep cfg`; pending taint forces abstract `.taintedRecovery`
blocking both drain and child claims; and non-local, hierarchical, health-gated,
or merge-queue slots refuse local fallback when `allow_unsafe = false`.
-/
theorem thm12_nats_multikey_cas_refines_atomic_tree
    (cfg : HealthThresholds)
    (ns ns' : NatsTreeState) (act : NatsAction)
    (is_local_node is_hierarchical is_health_gated is_merge_queue : Bool) :
    (NatsTreeInv ns → NatsStep cfg ns act ns' →
      NatsTreeInv ns' ∧
      (absNats ns' = absNats ns ∨ ∃ a : TreeAction, TreeStep cfg (absNats ns) a (absNats ns'))) ∧
    (ns.pending_taint = true →
      (absNats ns).parent_state = .taintedRecovery ∧
      drainAdmitted (absNats ns) = false ∧
      childAdmitted (absNats ns) = false) ∧
    ((is_local_node = false ∨ is_hierarchical = true ∨ is_health_gated = true ∨ is_merge_queue = true) →
      natsPartitionFallbackAllowed is_local_node is_hierarchical is_health_gated is_merge_queue false = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h_inv h_step
    cases h_step with
    | claim_child h_ok =>
      refine ⟨?_, Or.inr ⟨.claimChild, TreeStep.claim_child (absNats ns) h_ok⟩⟩
      intro h_eq
      cases h_eq
    | release_child_atomic smp h_pos h_nd =>
      have h_abs_nd : (absNats ns).parent_state ≠ .exclusiveDrain := by
        unfold absNats
        dsimp only
        cases ns.pending_taint with
        | true => intro h; cases h
        | false => exact h_nd
      refine ⟨?_, Or.inr ⟨.releaseChild smp, TreeStep.release_child (absNats ns) smp h_pos h_abs_nd⟩⟩
      intro h_eq
      dsimp only at h_eq
      by_cases h_tr : (absNats ns).parent_state = .taintedRecovery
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
    | release_child_deferred_taint smp h_pos h_nd h_dirty =>
      have h_abs_nd : (absNats ns).parent_state ≠ .exclusiveDrain := by
        unfold absNats
        dsimp only
        cases ns.pending_taint with
        | true => intro h; cases h
        | false => exact h_nd
      have h_step_abs := @TreeStep.release_child cfg (absNats ns) smp h_pos h_abs_nd
      have h_post :
          ({ parent_state :=
              if (absNats ns).parent_state = .taintedRecovery then
                .taintedRecovery
              else if isHealthSampleClean cfg smp then
                (if (absNats ns).active_children - 1 = 0 then .cleanFree else .held)
              else
                .taintedRecovery
             active_children := (absNats ns).active_children - 1
             fencing_token := (absNats ns).fencing_token + 1 } : SlotTreeState) =
          absNats { parent_state := ns.parent_state
                    active_children := ns.active_children - 1
                    pending_taint := true
                    fencing_token := ns.fencing_token + 1 } := by
        by_cases h_tr : (absNats ns).parent_state = .taintedRecovery
        · rw [if_pos h_tr]
          rfl
        · rw [if_neg h_tr, if_neg (by rw [h_dirty]; decide)]
          rfl
      rw [h_post] at h_step_abs
      refine ⟨?_, Or.inr ⟨.releaseChild smp, h_step_abs⟩⟩
      intro h_eq
      exact absurd h_eq h_nd
    | reconcile_pending_taint h_pend =>
      refine ⟨?_, Or.inl ?_⟩
      · intro h_eq
        cases h_eq
      · simp [absNats, h_pend]
    | claim_drain h_ok =>
      refine ⟨?_, Or.inr ⟨.claimDrain, TreeStep.claim_drain (absNats ns) h_ok⟩⟩
      intro _
      unfold drainAdmitted at h_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h_ok
      exact ⟨h_ok.2, rfl⟩
    | release_drain smp h_drain =>
      have h_no_pend : ns.pending_taint = false := (h_inv h_drain).2
      have h_abs_drain : (absNats ns).parent_state = .exclusiveDrain := by
        unfold absNats
        dsimp only
        rw [h_no_pend]
        exact h_drain
      refine ⟨?_, Or.inr ⟨.releaseDrain smp, TreeStep.release_drain (absNats ns) smp h_abs_drain⟩⟩
      intro h_eq
      dsimp only at h_eq
      unfold evalReleaseHealth at h_eq
      split at h_eq <;> cases h_eq
    | clear_taint smp h_taint h_no_pend h_zero h_clean =>
      have h_abs_taint : (absNats ns).parent_state = .taintedRecovery := by
        unfold absNats
        dsimp only
        rw [h_no_pend]
        exact h_taint
      refine ⟨?_, Or.inr ⟨.clearTaint smp, TreeStep.clear_taint (absNats ns) smp h_abs_taint h_zero h_clean⟩⟩
      intro h_eq
      cases h_eq
  · intro h_pend
    have h_pt : (absNats ns).parent_state = .taintedRecovery := by
      simp [absNats, h_pend]
    refine ⟨h_pt, ?_, ?_⟩
    · unfold drainAdmitted
      rw [h_pt]
      rfl
    · unfold childAdmitted
      rw [h_pt]
      rfl
  · intro h_disj
    unfold natsPartitionFallbackAllowed
    rcases h_disj with h_loc | h_hier | h_hg | h_mq
    · rw [h_loc]; rfl
    · rw [h_hier]; simp
    · rw [h_hg]; simp
    · rw [h_mq]; simp

/-! ### True Single-Key Write-Ahead Pending-Taint, Parent-Clear Barrier & CAS Reconciliation Ranking -/

/-- Non-atomic multi-key NATS KV state for a parent slot and arbitrary finite child IDs. -/
structure MultiKeyNatsState where
  parent_state : SlotHealthState
  parent_direct_taint : Bool
  holders : List Nat
  tainted_children : List Nat
  pending_taints : List Nat
  fencing_token : Nat
  deriving DecidableEq, Repr

def MultiKeyNatsState.init : MultiKeyNatsState :=
  { parent_state := .cleanFree
    parent_direct_taint := false
    holders := []
    tainted_children := []
    pending_taints := []
    fencing_token := 0 }

structure AbstractParentSlot where
  parent_state : SlotHealthState
  active_holders : Nat
  fencing_token : Nat
  deriving DecidableEq, Repr

/-- Fail-closed abstraction map: any pending taint or tainted child forces abstract parent `taintedRecovery`. -/
def absMultiKey (st : MultiKeyNatsState) : AbstractParentSlot :=
  let eff_state :=
    if !st.pending_taints.isEmpty || !st.tainted_children.isEmpty then
      .taintedRecovery
    else
      st.parent_state
  { parent_state := eff_state
    active_holders := st.holders.length
    fencing_token := st.fencing_token }

def reserveParentAdmittedWA (st : MultiKeyNatsState) : Bool :=
  decide (st.parent_state = .cleanFree) &&
  st.holders.isEmpty &&
  st.pending_taints.isEmpty &&
  st.tainted_children.isEmpty

def childAdmittedWA (st : MultiKeyNatsState) : Bool :=
  decide (st.parent_state = .held) &&
  st.pending_taints.isEmpty &&
  st.tainted_children.isEmpty

def drainAdmittedWA (st : MultiKeyNatsState) : Bool :=
  decide (st.parent_state = .cleanFree) &&
  st.holders.isEmpty &&
  st.pending_taints.isEmpty &&
  st.tainted_children.isEmpty

/-- Strict parent clear gate across an arbitrary finite set of children: blocks while any tainted/pending child remains. -/
def clearParentAdmittedStrict (cfg : HealthThresholds) (st : MultiKeyNatsState) (smp : HealthSample) : Bool :=
  decide (st.parent_state = .taintedRecovery) &&
  st.holders.isEmpty &&
  st.pending_taints.isEmpty &&
  st.tainted_children.isEmpty &&
  isHealthSampleClean cfg smp

/-- Unguarded parent clear predicate checking only `holders.isEmpty` (omitting `tainted_children`). -/
def clearParentAdmittedUnguarded (cfg : HealthThresholds) (st : MultiKeyNatsState) (smp : HealthSample) : Bool :=
  decide (st.parent_state = .taintedRecovery) &&
  st.holders.isEmpty &&
  isHealthSampleClean cfg smp

def partitionFallbackAdmitted
    (slot_is_local_only fallback_opt_in transport_err insecure_auth_refused : Bool) : Bool :=
  slot_is_local_only && fallback_opt_in && transport_err && (!insecure_auth_refused)

/-- Pure single-key NATS KV actions (every constructor mutates at most one KV key). -/
inductive WriteAheadAction where
  | reserveParentHeld
  | insertChildHolder (cid : Nat)
  | stagePendingTaint (cid : Nat) (smp : HealthSample)
  | commitChildTaint (cid : Nat)
  | materializeParentTaint (cid : Nat)
  | deleteTaintedHolder (cid : Nat)
  | reconcileClearPending (cid : Nat)
  | deleteCleanHolder (cid : Nat) (smp : HealthSample)
  | reconcileResetEmptyHeldParent
  | claimDrain
  | releaseDrain (smp : HealthSample)
  | clearChildTaint (cid : Nat) (smp : HealthSample)
  | autoCleanParentAfterChildren
  | clearParentTaintStrict (smp : HealthSample)
  deriving DecidableEq, Repr

inductive WriteAheadNatsStep (cfg : HealthThresholds) :
    MultiKeyNatsState → WriteAheadAction → MultiKeyNatsState → Prop where
  | reserve_parent_held (st : MultiKeyNatsState)
      (h_ok : reserveParentAdmittedWA st = true) :
      WriteAheadNatsStep cfg st .reserveParentHeld
        { st with parent_state := .held, fencing_token := st.fencing_token + 1 }
  | insert_child_holder (st : MultiKeyNatsState) (cid : Nat)
      (h_ok : childAdmittedWA st = true)
      (h_fresh : cid ∉ st.holders) :
      WriteAheadNatsStep cfg st (.insertChildHolder cid)
        { st with holders := cid :: st.holders, fencing_token := st.fencing_token + 1 }
  | stage_pending_taint (st : MultiKeyNatsState) (cid : Nat) (smp : HealthSample)
      (h_in : cid ∈ st.holders)
      (h_not_drain : st.parent_state ≠ .exclusiveDrain)
      (h_dirty : isHealthSampleClean cfg smp = false)
      (h_fresh_p : cid ∉ st.pending_taints) :
      WriteAheadNatsStep cfg st (.stagePendingTaint cid smp)
        { st with pending_taints := cid :: st.pending_taints }
  | commit_child_taint (st : MultiKeyNatsState) (cid : Nat)
      (h_pend : cid ∈ st.pending_taints)
      (h_fresh_tc : cid ∉ st.tainted_children) :
      WriteAheadNatsStep cfg st (.commitChildTaint cid)
        { st with tainted_children := cid :: st.tainted_children }
  | materialize_parent_taint (st : MultiKeyNatsState) (cid : Nat)
      (h_pend : cid ∈ st.pending_taints)
      (h_tc : cid ∈ st.tainted_children) :
      WriteAheadNatsStep cfg st (.materializeParentTaint cid)
        { st with parent_state := .taintedRecovery, fencing_token := st.fencing_token + 1 }
  | delete_tainted_holder (st : MultiKeyNatsState) (cid : Nat)
      (h_pend : cid ∈ st.pending_taints)
      (h_tc : cid ∈ st.tainted_children)
      (h_pt : st.parent_state = .taintedRecovery)
      (h_in : cid ∈ st.holders) :
      WriteAheadNatsStep cfg st (.deleteTaintedHolder cid)
        { st with holders := st.holders.filter (· != cid) }
  | reconcile_clear_pending (st : MultiKeyNatsState) (cid : Nat)
      (h_pend : cid ∈ st.pending_taints)
      (h_pt : st.parent_state = .taintedRecovery)
      (h_tc : cid ∈ st.tainted_children)
      (h_no_h : cid ∉ st.holders) :
      WriteAheadNatsStep cfg st (.reconcileClearPending cid)
        { st with pending_taints := st.pending_taints.filter (· != cid) }
  | delete_clean_holder (st : MultiKeyNatsState) (cid : Nat) (smp : HealthSample)
      (h_in : cid ∈ st.holders)
      (h_not_pend : cid ∉ st.pending_taints)
      (h_not_drain : st.parent_state ≠ .exclusiveDrain)
      (h_clean : isHealthSampleClean cfg smp = true) :
      WriteAheadNatsStep cfg st (.deleteCleanHolder cid smp)
        { st with holders := st.holders.filter (· != cid), fencing_token := st.fencing_token + 1 }
  | reconcile_reset_empty_held_parent (st : MultiKeyNatsState)
      (h_held : st.parent_state = .held)
      (h_no_h : st.holders = [])
      (h_no_p : st.pending_taints = [])
      (h_no_tc : st.tainted_children = []) :
      WriteAheadNatsStep cfg st .reconcileResetEmptyHeldParent
        { st with parent_state := .cleanFree, fencing_token := st.fencing_token + 1 }
  | claim_drain (st : MultiKeyNatsState)
      (h_ok : drainAdmittedWA st = true) :
      WriteAheadNatsStep cfg st .claimDrain
        { st with parent_state := .exclusiveDrain, fencing_token := st.fencing_token + 1 }
  | release_drain (st : MultiKeyNatsState) (smp : HealthSample)
      (h_drain : st.parent_state = .exclusiveDrain) :
      WriteAheadNatsStep cfg st (.releaseDrain smp)
        { st with
          parent_state := evalReleaseHealth cfg smp
          parent_direct_taint := !(isHealthSampleClean cfg smp)
          fencing_token := st.fencing_token + 1 }
  | clear_child_taint (st : MultiKeyNatsState) (cid : Nat) (smp : HealthSample)
      (h_tc : cid ∈ st.tainted_children)
      (h_no_h : cid ∉ st.holders)
      (h_no_p : cid ∉ st.pending_taints)
      (h_clean : isHealthSampleClean cfg smp = true) :
      WriteAheadNatsStep cfg st (.clearChildTaint cid smp)
        { st with tainted_children := st.tainted_children.filter (· != cid), fencing_token := st.fencing_token + 1 }
  | auto_clean_parent_after_children (st : MultiKeyNatsState)
      (h_tr : st.parent_state = .taintedRecovery)
      (h_no_direct : st.parent_direct_taint = false)
      (h_no_h : st.holders = [])
      (h_no_p : st.pending_taints = [])
      (h_no_tc : st.tainted_children = []) :
      WriteAheadNatsStep cfg st .autoCleanParentAfterChildren
        { st with parent_state := .cleanFree, fencing_token := st.fencing_token + 1 }
  | clear_parent_taint_strict (st : MultiKeyNatsState) (smp : HealthSample)
      (h_ok : clearParentAdmittedStrict cfg st smp = true) :
      WriteAheadNatsStep cfg st (.clearParentTaintStrict smp)
        { st with parent_state := .cleanFree, parent_direct_taint := false, fencing_token := st.fencing_token + 1 }

inductive WriteAheadNatsSteps (cfg : HealthThresholds) :
    Nat → MultiKeyNatsState → MultiKeyNatsState → Prop where
  | zero (st : MultiKeyNatsState) : WriteAheadNatsSteps cfg 0 st st
  | succ {m : Nat} {s1 s2 s3 : MultiKeyNatsState} {a : WriteAheadAction}
      (h_step : WriteAheadNatsStep cfg s1 a s2)
      (h_rest : WriteAheadNatsSteps cfg m s2 s3) :
      WriteAheadNatsSteps cfg (m + 1) s1 s3

def WriteAheadNatsReachable (cfg : HealthThresholds) (s1 s2 : MultiKeyNatsState) : Prop :=
  ∃ m, WriteAheadNatsSteps cfg m s1 s2

def WriteAheadInv (st : MultiKeyNatsState) : Prop :=
  (st.parent_state = .exclusiveDrain →
    st.holders = [] ∧ st.pending_taints = [] ∧ st.tainted_children = []) ∧
  (st.parent_state = .cleanFree →
    st.holders = [] ∧ st.pending_taints = [] ∧ st.tainted_children = []) ∧
  (st.tainted_children ≠ [] →
    st.parent_state = .taintedRecovery ∨ st.pending_taints ≠ [])

private theorem writeAheadSteps_trans {cfg : HealthThresholds} {m1 m2 : Nat} {s1 s2 s3 : MultiKeyNatsState}
    (h1 : WriteAheadNatsSteps cfg m1 s1 s2) (h2 : WriteAheadNatsSteps cfg m2 s2 s3) :
    WriteAheadNatsSteps cfg (m1 + m2) s1 s3 := by
  induction h1 with
  | zero => simpa using h2
  | succ hs _ ih =>
    have h := WriteAheadNatsSteps.succ hs (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem writeAheadInv_init : WriteAheadInv MultiKeyNatsState.init := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · intro h; exact absurd rfl h

private theorem list_isEmpty_eq_true_iff {α : Type} (xs : List α) :
    xs.isEmpty = true ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons _ _ => simp

private theorem list_filter_ne_length_lt (xs : List Nat) (x : Nat) (hmem : x ∈ xs) :
    (xs.filter (· != x)).length < xs.length := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hmem with
    | head =>
      have hb : (x != x) = false := by simp
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hle : (tl.filter (· != x)).length ≤ tl.length := List.length_filter_le _ _
      omega
    | tail _ htl =>
      have hlt := ih htl
      by_cases heq : (hd != x) = true
      · simp only [heq, ↓reduceIte, List.length_cons]; omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]; omega

private theorem list_not_mem_filter_ne (xs : List Nat) (x : Nat) :
    x ∉ xs.filter (· != x) := by
  intro hmem
  have hp := (List.mem_filter.mp hmem).2
  simp at hp

private theorem writeAheadInv_step {cfg : HealthThresholds} {s1 s2 : MultiKeyNatsState} {a : WriteAheadAction}
    (h_inv : WriteAheadInv s1) (h_step : WriteAheadNatsStep cfg s1 a s2) :
    WriteAheadInv s2 ∧ s1.fencing_token ≤ s2.fencing_token := by
  rcases h_inv with ⟨h_drain, h_clean_inv, h_tc_dur⟩
  cases h_step with
  | reserve_parent_held h_ok =>
    unfold reserveParentAdmittedWA at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, list_isEmpty_eq_true_iff] at h_ok
    rcases h_ok with ⟨⟨⟨_, _⟩, _⟩, htc⟩
    exact ⟨⟨(fun h => by cases h), (fun h => by cases h), (fun h => absurd htc h)⟩, by dsimp; omega⟩
  | insert_child_holder cid h_ok _ =>
    unfold childAdmittedWA at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, list_isEmpty_eq_true_iff] at h_ok
    rcases h_ok with ⟨⟨h_held, _⟩, htc⟩
    exact ⟨⟨(fun h => by rw [h_held] at h; cases h), (fun h => by rw [h_held] at h; cases h),
      (fun h => absurd htc h)⟩, by dsimp; omega⟩
  | stage_pending_taint cid _ h_in h_nd _ _ =>
    have h_not_clean : s1.parent_state ≠ .cleanFree := by
      intro hc; have hh := (h_clean_inv hc).1; rw [hh] at h_in; cases h_in
    exact ⟨⟨(fun h => absurd h h_nd), (fun h => absurd h h_not_clean), (fun _ => Or.inr (by simp))⟩, Nat.le_refl _⟩
  | commit_child_taint cid h_pend _ =>
    have h_p_ne : s1.pending_taints ≠ [] := by intro hnil; rw [hnil] at h_pend; cases h_pend
    have h_not_drain : s1.parent_state ≠ .exclusiveDrain := fun hd => h_p_ne (h_drain hd).2.1
    have h_not_clean : s1.parent_state ≠ .cleanFree := fun hc => h_p_ne (h_clean_inv hc).2.1
    exact ⟨⟨(fun h => absurd h h_not_drain), (fun h => absurd h h_not_clean), (fun _ => Or.inr h_p_ne)⟩, Nat.le_refl _⟩
  | materialize_parent_taint _ _ _ =>
    exact ⟨⟨(fun h => by cases h), (fun h => by cases h), (fun _ => Or.inl rfl)⟩, by dsimp; omega⟩
  | delete_tainted_holder _ _ _ h_pt _ =>
    exact ⟨⟨(fun h => by rw [h_pt] at h; cases h), (fun h => by rw [h_pt] at h; cases h), (fun _ => Or.inl h_pt)⟩, Nat.le_refl _⟩
  | reconcile_clear_pending _ _ h_pt _ _ =>
    exact ⟨⟨(fun h => by rw [h_pt] at h; cases h), (fun h => by rw [h_pt] at h; cases h), (fun _ => Or.inl h_pt)⟩, Nat.le_refl _⟩
  | delete_clean_holder _ _ h_in _ h_nd _ =>
    have h_not_clean : s1.parent_state ≠ .cleanFree := by
      intro hc; have hh := (h_clean_inv hc).1; rw [hh] at h_in; cases h_in
    exact ⟨⟨(fun h => absurd h h_nd), (fun h => absurd h h_not_clean), h_tc_dur⟩, by dsimp; omega⟩
  | reconcile_reset_empty_held_parent _ h_no_h h_no_p h_no_tc =>
    exact ⟨⟨(fun h => by cases h), (fun _ => ⟨h_no_h, h_no_p, h_no_tc⟩), (fun h => absurd h_no_tc h)⟩, by dsimp; omega⟩
  | claim_drain h_ok =>
    unfold drainAdmittedWA at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, list_isEmpty_eq_true_iff] at h_ok
    rcases h_ok with ⟨⟨⟨_, hh⟩, hp⟩, htc⟩
    exact ⟨⟨(fun _ => ⟨hh, hp, htc⟩), (fun h => by cases h), (fun h => absurd htc h)⟩, by dsimp; omega⟩
  | release_drain smp h_drain_eq =>
    have h_zero := h_drain h_drain_eq
    unfold evalReleaseHealth
    by_cases hc : isHealthSampleClean cfg smp = true
    · simp only [hc, ↓reduceIte]
      exact ⟨⟨(fun h => by cases h), (fun _ => h_zero), (fun h => absurd h_zero.2.2 h)⟩, by omega⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨(fun h => by cases h), (fun h => by cases h), (fun _ => Or.inl rfl)⟩, by omega⟩
  | clear_child_taint _ _ h_tc _ _ _ =>
    have h_tc_ne : s1.tainted_children ≠ [] := by intro hnil; rw [hnil] at h_tc; cases h_tc
    have h_not_drain : s1.parent_state ≠ .exclusiveDrain := fun hd => h_tc_ne (h_drain hd).2.2
    have h_not_clean : s1.parent_state ≠ .cleanFree := fun hc => h_tc_ne (h_clean_inv hc).2.2
    exact ⟨⟨(fun h => absurd h h_not_drain), (fun h => absurd h h_not_clean), (fun _ => h_tc_dur h_tc_ne)⟩, by dsimp; omega⟩
  | auto_clean_parent_after_children _ _ h_no_h h_no_p h_no_tc =>
    exact ⟨⟨(fun h => by cases h), (fun _ => ⟨h_no_h, h_no_p, h_no_tc⟩), (fun h => absurd h_no_tc h)⟩, by dsimp; omega⟩
  | clear_parent_taint_strict _ h_ok =>
    unfold clearParentAdmittedStrict at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, list_isEmpty_eq_true_iff] at h_ok
    rcases h_ok with ⟨⟨⟨⟨_, hh⟩, hp⟩, htc⟩, _⟩
    exact ⟨⟨(fun h => by cases h), (fun _ => ⟨hh, hp, htc⟩), (fun h => absurd htc h)⟩, by dsimp; omega⟩

private theorem writeAheadSteps_inv {cfg : HealthThresholds} {m : Nat} {s1 s2 : MultiKeyNatsState}
    (h_inv : WriteAheadInv s1) (h_steps : WriteAheadNatsSteps cfg m s1 s2) :
    WriteAheadInv s2 ∧ s1.fencing_token ≤ s2.fencing_token := by
  induction h_steps with
  | zero => exact ⟨h_inv, Nat.le_refl _⟩
  | succ h_step _ ih =>
    have hs := writeAheadInv_step h_inv h_step
    have hr := ih hs.1
    exact ⟨hr.1, Nat.le_trans hs.2 hr.2⟩

private theorem writeAhead_reconcile_4k
    (cfg : HealthThresholds) (st : MultiKeyNatsState) (h_inv : WriteAheadInv st) :
    ∃ (m : Nat) (st' : MultiKeyNatsState),
      m ≤ 4 * st.pending_taints.length ∧
      WriteAheadNatsSteps cfg m st st' ∧
      WriteAheadInv st' ∧
      st'.pending_taints = [] ∧
      (st.pending_taints ≠ [] → st'.parent_state = .taintedRecovery) := by
  suffices h_gen : ∀ (k : Nat) (s : MultiKeyNatsState),
      s.pending_taints.length ≤ k → WriteAheadInv s →
      ∃ (m : Nat) (s' : MultiKeyNatsState),
        m ≤ 4 * s.pending_taints.length ∧
        WriteAheadNatsSteps cfg m s s' ∧
        WriteAheadInv s' ∧
        s'.pending_taints = [] ∧
        (s.pending_taints ≠ [] → s'.parent_state = .taintedRecovery) by
    exact h_gen st.pending_taints.length st (Nat.le_refl _) h_inv
  intro k
  induction k with
  | zero =>
    intro s hle hs_inv
    have hnil : s.pending_taints = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
    exact ⟨0, s, by omega, WriteAheadNatsSteps.zero s, hs_inv, hnil, fun h => absurd hnil h⟩
  | succ n ih =>
    intro s hle hs_inv
    cases hpl : s.pending_taints with
    | nil =>
      exact ⟨0, s, by omega, WriteAheadNatsSteps.zero s, hs_inv, hpl, fun h => absurd rfl h⟩
    | cons cid rest =>
      have h_cid_in : cid ∈ s.pending_taints := by rw [hpl]; exact List.mem_cons_self
      have h_stepA : ∃ (mA : Nat) (sA : MultiKeyNatsState),
          mA ≤ 1 ∧ WriteAheadNatsSteps cfg mA s sA ∧ WriteAheadInv sA ∧
          sA.pending_taints = s.pending_taints ∧ cid ∈ sA.tainted_children := by
        by_cases htc : cid ∈ s.tainted_children
        · exact ⟨0, s, Nat.zero_le 1, WriteAheadNatsSteps.zero s, hs_inv, rfl, htc⟩
        · let st_c : MultiKeyNatsState := { s with tainted_children := cid :: s.tainted_children }
          have hst : WriteAheadNatsStep cfg s (.commitChildTaint cid) st_c :=
            WriteAheadNatsStep.commit_child_taint s cid h_cid_in htc
          exact ⟨1, st_c, Nat.le_refl 1, WriteAheadNatsSteps.succ hst (WriteAheadNatsSteps.zero _),
            (writeAheadInv_step hs_inv hst).1, rfl, List.mem_cons_self⟩
      rcases h_stepA with ⟨mA, sA, hmA, hstepsA, hinvA, hpA, htcA⟩
      have h_cid_inA : cid ∈ sA.pending_taints := by rw [hpA]; exact h_cid_in
      let sB : MultiKeyNatsState := { sA with parent_state := .taintedRecovery, fencing_token := sA.fencing_token + 1 }
      have hstB : WriteAheadNatsStep cfg sA (.materializeParentTaint cid) sB :=
        WriteAheadNatsStep.materialize_parent_taint sA cid h_cid_inA htcA
      have hinvB := (writeAheadInv_step hinvA hstB).1
      have h_stepC : ∃ (mC : Nat) (sC : MultiKeyNatsState),
          mC ≤ 1 ∧ WriteAheadNatsSteps cfg mC sB sC ∧ WriteAheadInv sC ∧
          sC.parent_state = .taintedRecovery ∧ sC.pending_taints = sA.pending_taints ∧
          cid ∈ sC.tainted_children ∧ cid ∉ sC.holders := by
        by_cases hin : cid ∈ sB.holders
        · let sH : MultiKeyNatsState := { sB with holders := sB.holders.filter (· != cid) }
          have hstH : WriteAheadNatsStep cfg sB (.deleteTaintedHolder cid) sH :=
            WriteAheadNatsStep.delete_tainted_holder sB cid h_cid_inA htcA rfl hin
          exact ⟨1, sH, Nat.le_refl 1, WriteAheadNatsSteps.succ hstH (WriteAheadNatsSteps.zero _),
            (writeAheadInv_step hinvB hstH).1, rfl, rfl, htcA, list_not_mem_filter_ne sB.holders cid⟩
        · exact ⟨0, sB, Nat.zero_le 1, WriteAheadNatsSteps.zero sB, hinvB, rfl, rfl, htcA, hin⟩
      rcases h_stepC with ⟨mC, sC, hmC, hstepsC, hinvC, hptC, hpC, htcC, hnohC⟩
      have h_cid_inC : cid ∈ sC.pending_taints := by rw [hpC]; exact h_cid_inA
      let sD : MultiKeyNatsState := { sC with pending_taints := sC.pending_taints.filter (· != cid) }
      have hstD : WriteAheadNatsStep cfg sC (.reconcileClearPending cid) sD :=
        WriteAheadNatsStep.reconcile_clear_pending sC cid h_cid_inC hptC htcC hnohC
      have hinvD := (writeAheadInv_step hinvC hstD).1
      have hstepsAD := writeAheadSteps_trans
        (writeAheadSteps_trans hstepsA (WriteAheadNatsSteps.succ hstB (WriteAheadNatsSteps.zero _)))
        (writeAheadSteps_trans hstepsC (WriteAheadNatsSteps.succ hstD (WriteAheadNatsSteps.zero _)))
      have hlen_lt : sD.pending_taints.length < s.pending_taints.length := by
        have hlt := list_filter_ne_length_lt sA.pending_taints cid h_cid_inA
        simpa [sD, hpC, hpA] using hlt
      have hlen_le_n : sD.pending_taints.length ≤ n := by
        rw [hpl] at hle hlen_lt; simp only [List.length_cons] at hle hlen_lt; omega
      rcases ih sD hlen_le_n hinvD with ⟨mR, sDone, hmR, hstepsR, hinvDone, hpDone, hptDone⟩
      have h_parent_tr : sDone.parent_state = .taintedRecovery := by
        cases hpc : sD.pending_taints with
        | nil =>
          rw [hpc] at hmR
          have hm0 : mR = 0 := by simp at hmR; omega
          subst hm0; cases hstepsR; exact hptC
        | cons _ _ => exact hptDone (by rw [hpc]; simp)
      refine ⟨((mA + 1) + (mC + 1)) + mR, sDone, ?_, writeAheadSteps_trans hstepsAD hstepsR,
        hinvDone, hpDone, fun _ => h_parent_tr⟩
      rw [hpl] at hlen_lt; omega

/-- Unguarded transition omitting write-ahead pending-taint staging before committing a child taint. -/
inductive UnguardedCommitChildTaintStep : MultiKeyNatsState → MultiKeyNatsState → Prop where
  | commit_without_writeahead (st : MultiKeyNatsState) (cid : Nat)
      (h_in : cid ∈ st.holders)
      (h_no_pend : st.pending_taints = []) :
      UnguardedCommitChildTaintStep st
        { st with holders := st.holders.filter (· != cid), tainted_children := cid :: st.tainted_children }

/--
Theorem 12b (Single-Key Write-Ahead Pending-Taint, Parent-Clear Barrier & Counterexamples):
1. Every state reachable via arbitrary single-key NATS KV steps (`WriteAheadNatsReachable`)
   preserves `WriteAheadInv`; any pending taint or tainted child forces `(absMultiKey st).parent_state = .taintedRecovery`,
   blocks both `drainAdmittedWA` and `childAdmittedWA`, and denies `clearParentAdmittedStrict`.
2. From any `WriteAheadInv` state, single-key reconciliation clears all `k` pending taints in `<= 4 * k` steps.
3. Counterexamples: an unguarded transition omitting write-ahead staging moves a valid `WriteAheadInv` state
   into `¬ WriteAheadInv` (dropping parent taint), omitting the tainted-children check allows
   `clearParentAdmittedUnguarded = true` while `clearParentAdmittedStrict = false`, and
   `partitionFallbackAdmitted` fails closed on auth refusal or non-local slots.
-/
theorem thm12b_writeahead_pending_taint_and_parent_clear_barrier
    (cfg : HealthThresholds) (st : MultiKeyNatsState) (smp : HealthSample)
    (slot_local opt_in terr : Bool)
    (h_reach : WriteAheadNatsReachable cfg MultiKeyNatsState.init st) :
    WriteAheadInv st ∧
    ((st.pending_taints ≠ [] ∨ st.tainted_children ≠ []) →
      (absMultiKey st).parent_state = .taintedRecovery ∧
      drainAdmittedWA st = false ∧
      childAdmittedWA st = false ∧
      clearParentAdmittedStrict cfg st smp = false) ∧
    (∃ (m : Nat) (st' : MultiKeyNatsState),
      m ≤ 4 * st.pending_taints.length ∧
      WriteAheadNatsSteps cfg m st st' ∧
      WriteAheadInv st' ∧
      st'.pending_taints = [] ∧
      (st.pending_taints ≠ [] → st'.parent_state = .taintedRecovery)) ∧
    (∃ s_ok s_bad : MultiKeyNatsState,
      WriteAheadInv s_ok ∧
      UnguardedCommitChildTaintStep s_ok s_bad ∧
      ¬ WriteAheadInv s_bad ∧
      drainAdmittedWA s_bad = false) ∧
    (let cfg0 : HealthThresholds := { max_vram_delta_x100 := 50, min_ram_avail_mb := 2048 }
     let clean0 : HealthSample := { finite_ok := true, vram_delta_x100 := 10, ram_avail_mb := 8192, custom_probe_ok := true }
     let st_par : MultiKeyNatsState :=
        { parent_state := .taintedRecovery, parent_direct_taint := false,
          holders := [], tainted_children := [1], pending_taints := [], fencing_token := 3 }
     clearParentAdmittedUnguarded cfg0 st_par clean0 = true ∧
     clearParentAdmittedStrict cfg0 st_par clean0 = false ∧
     partitionFallbackAdmitted slot_local opt_in terr true = false ∧
     partitionFallbackAdmitted false opt_in terr false = false) := by
  rcases h_reach with ⟨m, h_steps⟩
  have h_inv := (writeAheadSteps_inv writeAheadInv_init h_steps).1
  refine ⟨h_inv, ?_, writeAhead_reconcile_4k cfg st h_inv, ?_, ?_⟩
  · intro h_any
    cases h_any with
    | inl hp =>
      have hpe : st.pending_taints.isEmpty = false := by
        cases h : st.pending_taints with
        | nil => exact absurd h hp
        | cons _ _ => rfl
      exact ⟨by unfold absMultiKey; simp [hpe], by unfold drainAdmittedWA; simp [hpe],
             by unfold childAdmittedWA; simp [hpe], by unfold clearParentAdmittedStrict; simp [hpe]⟩
    | inr htc =>
      have htce : st.tainted_children.isEmpty = false := by
        cases h : st.tainted_children with
        | nil => exact absurd h htc
        | cons _ _ => rfl
      exact ⟨by unfold absMultiKey; simp [htce], by unfold drainAdmittedWA; simp [htce],
             by unfold childAdmittedWA; simp [htce], by unfold clearParentAdmittedStrict; simp [htce]⟩
  · let s_ok : MultiKeyNatsState :=
      { parent_state := .held, parent_direct_taint := false,
        holders := [1], tainted_children := [], pending_taints := [], fencing_token := 2 }
    have h_ok_inv : WriteAheadInv s_ok :=
      ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by simp [s_ok] at h)⟩
    have h_ug := UnguardedCommitChildTaintStep.commit_without_writeahead s_ok 1 (by simp [s_ok]) rfl
    refine ⟨s_ok, _, h_ok_inv, h_ug, ?_, by decide⟩
    intro hinv_b
    rcases hinv_b.2.2 (by simp [s_ok]) with htr | hp
    · cases htr
    · exact hp rfl
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · unfold partitionFallbackAdmitted; simp
    · unfold partitionFallbackAdmitted; simp

structure CasReconcileState where
  r_cas : Nat
  pending_queue : List Nat
  conflicts_on_head : Nat
  parent : ParentMode
  materialized_count : Nat
  deriving DecidableEq, Repr

def CasSafeInv (st : CasReconcileState) : Prop :=
  (st.pending_queue ≠ [] → st.parent ≠ .exclusive_drain) ∧
  (st.pending_queue ≠ [] → st.conflicts_on_head ≤ st.r_cas) ∧
  (st.materialized_count > 0 → st.parent = .tainted_recovery)

def reconcileRank (st : CasReconcileState) : Nat :=
  st.pending_queue.length * (st.r_cas + 1) +
  (if st.pending_queue.isEmpty then 0 else st.conflicts_on_head)

inductive FairCasStep : CasReconcileState → CasReconcileState → Prop where
  | cas_conflict (st : CasReconcileState)
      (h_ne : st.pending_queue ≠ [])
      (h_budget : 0 < st.conflicts_on_head) :
      FairCasStep st { st with conflicts_on_head := st.conflicts_on_head - 1 }
  | cas_commit_head (st : CasReconcileState) (hd : Nat) (tl : List Nat) (next_c : Nat)
      (h_eq : st.pending_queue = hd :: tl)
      (h_next_bound : next_c ≤ st.r_cas) :
      FairCasStep st {
        st with
        pending_queue := tl
        conflicts_on_head := if tl.isEmpty then 0 else next_c
        parent := .tainted_recovery
        materialized_count := st.materialized_count + 1
      }

inductive FairCasRun : Nat → CasReconcileState → CasReconcileState → Prop where
  | refl (st : CasReconcileState) : FairCasRun 0 st st
  | step {k : Nat} {s0 s1 s2 : CasReconcileState} :
      FairCasStep s0 s1 → FairCasRun k s1 s2 → FairCasRun (k + 1) s0 s2

inductive UnboundedCasConflictStep : CasReconcileState → CasReconcileState → Prop where
  | adversarial_conflict (st : CasReconcileState) (h_ne : st.pending_queue ≠ []) :
      UnboundedCasConflictStep st st

private theorem fair_cas_step_safe_and_rank (st st' : CasReconcileState)
    (h_inv : CasSafeInv st) (h_step : FairCasStep st st') :
    CasSafeInv st' ∧ reconcileRank st' < reconcileRank st := by
  cases h_step with
  | cas_conflict h_ne h_budget =>
    rcases h_inv with ⟨h_no_drain, h_cb, h_mat⟩
    have h_not_empty : st.pending_queue.isEmpty = false := by
      cases hq : st.pending_queue with
      | nil => exact False.elim (h_ne hq)
      | cons _ _ => rfl
    refine ⟨⟨h_no_drain, fun h => by dsimp at *; have hc := h_cb h; omega, h_mat⟩, ?_⟩
    unfold reconcileRank; simp [h_not_empty]; omega
  | cas_commit_head hd tl next_c h_eq h_next_bound =>
    constructor
    · refine ⟨fun _ => by simp, ?_, fun _ => rfl⟩
      intro htl_ne
      have h_tl_empty : tl.isEmpty = false := by
        cases tl with
        | nil => exact False.elim (htl_ne rfl)
        | cons _ _ => rfl
      simp [h_tl_empty]; exact h_next_bound
    · unfold reconcileRank; rw [h_eq]
      cases tl with
      | nil => simp; omega
      | cons _ t2 =>
        simp
        have hmul : (t2.length + 1 + 1) * (st.r_cas + 1) = (t2.length + 1) * (st.r_cas + 1) + (st.r_cas + 1) := by
          rw [Nat.add_mul]; simp
        omega

private theorem fair_cas_run_bounded {k : Nat} {s0 s1 : CasReconcileState}
    (h_run : FairCasRun k s0 s1) (h_inv : CasSafeInv s0) :
    k ≤ reconcileRank s0 ∧ CasSafeInv s1 := by
  induction h_run with
  | refl _ => exact ⟨Nat.zero_le _, h_inv⟩
  | step hs _ ih =>
    have h1 := fair_cas_step_safe_and_rank _ _ h_inv hs
    have h2 := ih h1.1
    exact ⟨by omega, h2.2⟩

private theorem worst_fair_cas_terminates :
    ∀ (bound : Nat) (st : CasReconcileState),
      reconcileRank st ≤ bound → CasSafeInv st →
      ∃ k ≤ bound, ∃ st_end : CasReconcileState,
        FairCasRun k st st_end ∧ CasSafeInv st_end ∧
        st_end.pending_queue = [] ∧
        (st.pending_queue ≠ [] → st_end.parent = .tainted_recovery) := by
  intro bound
  induction bound with
  | zero =>
    intro st h_le h_inv
    have h_nil : st.pending_queue = [] := by
      unfold reconcileRank at h_le
      cases hq : st.pending_queue with
      | nil => rfl
      | cons _ _ => rw [hq] at h_le; simp at h_le
    exact ⟨0, Nat.le_refl 0, st, FairCasRun.refl st, h_inv, h_nil, fun h => False.elim (h h_nil)⟩
  | succ b ih =>
    intro st h_le h_inv
    cases hq : st.pending_queue with
    | nil => exact ⟨0, Nat.zero_le _, st, FairCasRun.refl st, h_inv, hq, fun h => False.elim (h rfl)⟩
    | cons hd tl =>
      by_cases h_c : 0 < st.conflicts_on_head
      · have h_step := FairCasStep.cas_conflict st (by rw [hq]; intro hc; cases hc) h_c
        have h_res := fair_cas_step_safe_and_rank _ _ h_inv h_step
        rcases ih _ (by omega) h_res.1 with ⟨k, hk_le, st_end, h_run, h_end_inv, h_end_nil, h_end_taint⟩
        exact ⟨k + 1, by omega, st_end, FairCasRun.step h_step h_run, h_end_inv, h_end_nil,
          fun _ => h_end_taint (by simp [hq])⟩
      · let st1 : CasReconcileState := {
          st with
          pending_queue := tl
          conflicts_on_head := if tl.isEmpty then 0 else st.r_cas
          parent := .tainted_recovery
          materialized_count := st.materialized_count + 1
        }
        have h_step := FairCasStep.cas_commit_head st hd tl st.r_cas hq (Nat.le_refl _)
        have h_res := fair_cas_step_safe_and_rank st st1 h_inv h_step
        rcases ih st1 (by omega) h_res.1 with ⟨k, hk_le, st_end, h_run, h_end_inv, h_end_nil, _⟩
        have h_mat_gt : ∀ {n : Nat} {a b_st : CasReconcileState},
            FairCasRun n a b_st → a.materialized_count ≤ b_st.materialized_count := by
          intro n a b_st hr
          induction hr with
          | refl _ => exact Nat.le_refl _
          | step hs _ ihr =>
            cases hs with
            | cas_conflict _ _ => exact ihr
            | cas_commit_head _ _ _ _ _ => have h_le_m := ihr; dsimp at h_le_m; omega
        have h_end_mat : 0 < st_end.materialized_count := by
          have hm := h_mat_gt h_run; dsimp [st1] at hm; omega
        exact ⟨k + 1, by omega, st_end, FairCasRun.step h_step h_run, h_end_inv, h_end_nil,
          fun _ => h_end_inv.2.2 h_end_mat⟩

/--
Theorem 12c (Bounded-CAS Pending-Taint Reconciliation Ranking & Unbounded-CAS Livelock):
1. Under bounded per-entry CAS conflict budget `r_cas`, every `FairCasStep` preserves `CasSafeInv`
   and strictly decreases `reconcileRank`, no fair run exceeds `reconcileRank st` steps, every
   maximal (deadlock-terminal) fair run finishes with `pending_queue = []`, and reconciliation
   constructively empties `pending_queue` while materializing `.tainted_recovery`.
2. Without bounded contention (`UnboundedCasConflictStep`), any non-empty `pending_queue` admits
   an infinite livelock run preserving `CasSafeInv` forever while never emptying `pending_queue`.
-/
theorem thm12c_bounded_cas_reconciliation_ranking_and_livelock
    (st : CasReconcileState) (h_inv : CasSafeInv st) :
    (∀ st', FairCasStep st st' → CasSafeInv st' ∧ reconcileRank st' < reconcileRank st) ∧
    (∀ k st', FairCasRun k st st' → k ≤ reconcileRank st ∧ CasSafeInv st') ∧
    (∀ k st_end, FairCasRun k st st_end → (∀ st'', ¬ FairCasStep st_end st'') →
      st_end.pending_queue = []) ∧
    (∃ k ≤ reconcileRank st, ∃ st_end : CasReconcileState,
      FairCasRun k st st_end ∧
      CasSafeInv st_end ∧
      st_end.pending_queue = [] ∧
      (st.pending_queue ≠ [] → st_end.parent = .tainted_recovery)) ∧
    (st.pending_queue ≠ [] →
      ∃ run : Nat → CasReconcileState,
        run 0 = st ∧
        (∀ t, UnboundedCasConflictStep (run t) (run (t + 1))) ∧
        (∀ t, CasSafeInv (run t)) ∧
        (∀ t, (run t).pending_queue ≠ [])) := by
  refine ⟨
    fun st' hst => fair_cas_step_safe_and_rank st st' h_inv hst,
    fun _ _ hrun => fair_cas_run_bounded hrun h_inv,
    ?_,
    worst_fair_cas_terminates (reconcileRank st) st (Nat.le_refl _) h_inv,
    ?_
  ⟩
  · intro _ st_end _ h_term
    cases hq : st_end.pending_queue with
    | nil => rfl
    | cons hd tl =>
      exact False.elim (h_term _ (FairCasStep.cas_commit_head st_end hd tl 0 hq (Nat.zero_le _)))
  · intro h_ne
    exact ⟨fun _ => st, rfl, fun _ => UnboundedCasConflictStep.adversarial_conflict st h_ne,
      fun _ => h_inv, fun _ => h_ne⟩

/-! ### Constructive Finite-Writer Progress (`r_cas := N` Derived from Writer Cardinality) -/

/-- Finite-writer reconciliation topology: `remaining_writers` tracks pre-admitted peer writers
    that can still contend with the single reconciler while parent taint/drain blocks new admissions. -/
structure FiniteWriterCasState where
  remaining_writers : Nat
  pending_queue : List Nat
  conflicts_seen : Nat
  parent : ParentMode
  materialized_count : Nat
  deriving DecidableEq, Repr

/-- Safety and finite-writer cardinality invariant bounding cumulative CAS conflicts by `n_writers`. -/
def FiniteWriterInv (n_writers : Nat) (st : FiniteWriterCasState) : Prop :=
  st.remaining_writers + st.conflicts_seen ≤ n_writers ∧
  (st.pending_queue ≠ [] → st.parent ≠ .exclusive_drain) ∧
  (st.materialized_count > 0 → st.parent = .tainted_recovery)

/-- Exact finite-writer progress rank (`|pending_queue| + remaining_writers`). -/
def finiteWriterRank (st : FiniteWriterCasState) : Nat :=
  st.pending_queue.length + st.remaining_writers

/-- Projection discharging the abstract CAS conflict budget `r_cas := n_writers` of `CasReconcileState`. -/
def finiteWriterToCas (n_writers : Nat) (st : FiniteWriterCasState) : CasReconcileState :=
  { r_cas := n_writers
    pending_queue := st.pending_queue
    conflicts_on_head := if st.pending_queue.isEmpty then 0 else st.remaining_writers
    parent := st.parent
    materialized_count := st.materialized_count }

/-- Single-reconciler finite-writer steps where blocked child admission prevents `remaining_writers`
    from increasing and each pre-admitted peer writer causes at most one CAS conflict. -/
inductive FiniteWriterCasStep : FiniteWriterCasState → FiniteWriterCasState → Prop where
  | peer_writer_conflict (st : FiniteWriterCasState)
      (h_ne : st.pending_queue ≠ [])
      (h_writers : 0 < st.remaining_writers) :
      FiniteWriterCasStep st {
        st with
        remaining_writers := st.remaining_writers - 1
        conflicts_seen := st.conflicts_seen + 1
      }
  | peer_writer_quiet_exit (st : FiniteWriterCasState)
      (h_writers : 0 < st.remaining_writers) :
      FiniteWriterCasStep st {
        st with
        remaining_writers := st.remaining_writers - 1
      }
  | reconciler_commit_head (st : FiniteWriterCasState) (hd : Nat) (tl : List Nat)
      (h_eq : st.pending_queue = hd :: tl) :
      FiniteWriterCasStep st {
        st with
        pending_queue := tl
        parent := .tainted_recovery
        materialized_count := st.materialized_count + 1
      }

inductive FiniteWriterCasRun : Nat → FiniteWriterCasState → FiniteWriterCasState → Prop where
  | refl (st : FiniteWriterCasState) : FiniteWriterCasRun 0 st st
  | step {k : Nat} {s0 s1 s2 : FiniteWriterCasState} :
      FiniteWriterCasStep s0 s1 → FiniteWriterCasRun k s1 s2 → FiniteWriterCasRun (k + 1) s0 s2

private theorem finite_writer_step_inv_and_rank {n_writers : Nat} {st st' : FiniteWriterCasState}
    (h_inv : FiniteWriterInv n_writers st) (h_step : FiniteWriterCasStep st st') :
    FiniteWriterInv n_writers st' ∧
    st'.conflicts_seen ≤ n_writers ∧
    finiteWriterRank st' < finiteWriterRank st := by
  rcases h_inv with ⟨h_sum, h_nd, h_mat⟩
  cases h_step with
  | peer_writer_conflict _ h_w =>
    refine ⟨⟨by dsimp; omega, h_nd, h_mat⟩, by dsimp; omega, ?_⟩
    unfold finiteWriterRank; dsimp; omega
  | peer_writer_quiet_exit h_w =>
    refine ⟨⟨by dsimp; omega, h_nd, h_mat⟩, by dsimp; omega, ?_⟩
    unfold finiteWriterRank; dsimp; omega
  | reconciler_commit_head hd tl h_eq =>
    refine ⟨⟨h_sum, fun _ => by dsimp; decide, fun _ => rfl⟩, by dsimp; omega, ?_⟩
    unfold finiteWriterRank; rw [h_eq]; simp

private theorem finite_writer_run_bounded {n_writers k : Nat} {s0 s1 : FiniteWriterCasState}
    (h_inv : FiniteWriterInv n_writers s0) (h_run : FiniteWriterCasRun k s0 s1) :
    k ≤ finiteWriterRank s0 ∧
    FiniteWriterInv n_writers s1 ∧
    s1.conflicts_seen ≤ n_writers := by
  induction h_run with
  | refl _ => exact ⟨Nat.zero_le _, h_inv, by rcases h_inv with ⟨hs, _, _⟩; omega⟩
  | step hs _ ih =>
    have h1 := finite_writer_step_inv_and_rank h_inv hs
    have h2 := ih h1.1
    exact ⟨by omega, h2.2.1, h2.2.2⟩

private theorem finite_writer_mat_mono {k : Nat} {s0 s1 : FiniteWriterCasState}
    (h_run : FiniteWriterCasRun k s0 s1) :
    s0.materialized_count ≤ s1.materialized_count := by
  induction h_run with
  | refl _ => exact Nat.le_refl _
  | step hs _ ih =>
    cases hs with
    | peer_writer_conflict _ _ => exact ih
    | peer_writer_quiet_exit _ => exact ih
    | reconciler_commit_head _ _ _ => dsimp at ih; omega

private theorem finite_writer_terminates (n_writers : Nat) :
    ∀ (bound : Nat) (st : FiniteWriterCasState),
      finiteWriterRank st ≤ bound → FiniteWriterInv n_writers st →
      ∃ k ≤ bound, ∃ st_end : FiniteWriterCasState,
        FiniteWriterCasRun k st st_end ∧
        FiniteWriterInv n_writers st_end ∧
        st_end.pending_queue = [] ∧
        st_end.conflicts_seen ≤ n_writers ∧
        (st.pending_queue ≠ [] → st_end.parent = .tainted_recovery) := by
  intro bound
  induction bound with
  | zero =>
    intro st h_le h_inv
    have h_nil : st.pending_queue = [] := by
      unfold finiteWriterRank at h_le
      cases hq : st.pending_queue with
      | nil => rfl
      | cons _ _ => rw [hq] at h_le; simp at h_le
    exact ⟨0, Nat.le_refl 0, st, FiniteWriterCasRun.refl st, h_inv, h_nil,
      by rcases h_inv with ⟨hs, _, _⟩; omega, fun h => False.elim (h h_nil)⟩
  | succ b ih =>
    intro st h_le h_inv
    cases hq : st.pending_queue with
    | nil =>
      exact ⟨0, Nat.zero_le _, st, FiniteWriterCasRun.refl st, h_inv, hq,
        by rcases h_inv with ⟨hs, _, _⟩; omega, fun h => False.elim (h rfl)⟩
    | cons hd tl =>
      have h_step := FiniteWriterCasStep.reconciler_commit_head st hd tl hq
      have h1 := finite_writer_step_inv_and_rank h_inv h_step
      rcases ih _ (by omega) h1.1 with ⟨k, hk, st_end, h_run, h_end_inv, h_end_nil, h_end_cf, _⟩
      have h_mat_pos : 0 < st_end.materialized_count := by
        have hm := finite_writer_mat_mono h_run; dsimp at hm; omega
      exact ⟨k + 1, by omega, st_end, FiniteWriterCasRun.step h_step h_run, h_end_inv,
        h_end_nil, h_end_cf, fun _ => h_end_inv.2.2 h_mat_pos⟩

/--
Theorem 12d (Constructive Finite-Writer Progress & Derived `r_cas := N` Bound):
When parent taint/drain blocks new child admissions and at most `n_writers` pre-admitted peer
writers remain active, each peer writer can cause at most one CAS conflict with the single
reconciler:
1. Every `FiniteWriterCasStep` preserves `FiniteWriterInv n_writers`, bounds total conflicts by
   `n_writers`, and strictly decreases `finiteWriterRank = |pending_queue| + remaining_writers`.
2. Every run from `st` terminates within at most `st.pending_queue.length + st.remaining_writers`
   steps (`<= |Q| + N`) with `conflicts_seen <= n_writers`.
3. Every maximal (deadlock-terminal) finite-writer run empties `pending_queue` and exhausts all
   remaining peer writers (`remaining_writers = 0`).
4. Constructive convergence empties `pending_queue` in `<= |Q| + N` steps while materializing
   `.tainted_recovery`, and projects cleanly into `CasSafeInv (finiteWriterToCas n_writers st)`
   with `r_cas := n_writers`.
-/
theorem thm12d_finite_writer_cas_bound
    (n_writers : Nat) (st : FiniteWriterCasState)
    (h_inv : FiniteWriterInv n_writers st) :
    (∀ st', FiniteWriterCasStep st st' →
      FiniteWriterInv n_writers st' ∧
      st'.conflicts_seen ≤ n_writers ∧
      finiteWriterRank st' < finiteWriterRank st) ∧
    (∀ k st', FiniteWriterCasRun k st st' →
      k ≤ st.pending_queue.length + st.remaining_writers ∧
      FiniteWriterInv n_writers st' ∧
      st'.conflicts_seen ≤ n_writers) ∧
    (∀ k st_end, FiniteWriterCasRun k st st_end →
      (∀ st'', ¬ FiniteWriterCasStep st_end st'') →
      st_end.pending_queue = [] ∧ st_end.remaining_writers = 0) ∧
    (∃ k ≤ st.pending_queue.length + st.remaining_writers, ∃ st_end : FiniteWriterCasState,
      FiniteWriterCasRun k st st_end ∧
      FiniteWriterInv n_writers st_end ∧
      st_end.pending_queue = [] ∧
      st_end.conflicts_seen ≤ n_writers ∧
      (st.pending_queue ≠ [] → st_end.parent = .tainted_recovery)) ∧
    CasSafeInv (finiteWriterToCas n_writers st) := by
  refine ⟨
    fun _ hs => finite_writer_step_inv_and_rank h_inv hs,
    fun _ _ hr => finite_writer_run_bounded h_inv hr,
    ?_,
    finite_writer_terminates n_writers (finiteWriterRank st) st (Nat.le_refl _) h_inv,
    ?_
  ⟩
  · intro _ st_end _ h_term
    constructor
    · cases hq : st_end.pending_queue with
      | nil => rfl
      | cons hd tl =>
        exact False.elim (h_term _ (FiniteWriterCasStep.reconciler_commit_head st_end hd tl hq))
    · cases hw : st_end.remaining_writers with
      | zero => rfl
      | succ w =>
        exact False.elim (h_term _ (FiniteWriterCasStep.peer_writer_quiet_exit st_end (by omega)))
  · rcases h_inv with ⟨h_sum, h_nd, h_mat⟩
    refine ⟨h_nd, ?_, h_mat⟩
    intro hne
    unfold finiteWriterToCas
    have h_not_empty : st.pending_queue.isEmpty = false := by
      cases hq : st.pending_queue with
      | nil => exact False.elim (hne hq)
      | cons _ _ => rfl
    simp [h_not_empty]; omega

end ConvMeshSpec
