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

end ConvMeshSpec
