/-
ConvMeshSpec/MergeQueueAndDelegation.lean
=========================================
Module 3 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Models the serialized Git worktree merge queue (`git merge-tree --write-tree`
CAS tip linearizability, branch-ID uniqueness, and monotonic tip progression)
and lineage-aware single-use delegated CAS transfers with rollback retention.
-/

namespace ConvMeshSpec

/-- Pure-Init structural uniqueness predicate over merged branch identifiers. -/
def AllDistinct : List Nat → Prop
  | [] => True
  | b :: bs => b ∉ bs ∧ AllDistinct bs

/-- State of the serialized local worktree merge queue on a target branch. -/
structure MergeQueueState where
  tip : Nat
  merged_branches : List Nat
  queue_owner : Option Nat
  deriving DecidableEq, Repr

def MergeQueueState.init : MergeQueueState :=
  { tip := 0
    merged_branches := []
    queue_owner := none }

/-- Local merge-queue commit admission predicate (`worktree_queue.py`). -/
def mergeCommitAdmitted
    (st : MergeQueueState)
    (worker_cid : Nat)
    (manifest_peer_locked dirty_conflict verify_passed : Bool)
    (observed_base : Nat) : Bool :=
  decide (st.queue_owner = some worker_cid) &&
  !manifest_peer_locked &&
  !dirty_conflict &&
  verify_passed &&
  decide (observed_base = st.tip)

/-- Merge queue protocol actions. -/
inductive MergeAction where
  | acquireQueue (worker_cid : Nat)
  | commitWorktree (worker_cid branch_id observed_base : Nat)
      (manifest_peer_locked dirty_conflict verify_passed : Bool)
  | releaseQueue (worker_cid : Nat)
  deriving DecidableEq, Repr

/-- Small-step transitions of the serialized worktree merge queue. -/
inductive MergeStep : MergeQueueState → MergeAction → MergeQueueState → Prop where
  | acquire (st : MergeQueueState) (cid : Nat)
      (h_free : st.queue_owner = none) :
      MergeStep st (.acquireQueue cid) { st with queue_owner := some cid }
  | commit (st : MergeQueueState) (cid bid obs : Nat)
      (mlock dirty vpass : Bool)
      (h_fresh : bid ∉ st.merged_branches)
      (h_ok : mergeCommitAdmitted st cid mlock dirty vpass obs = true) :
      MergeStep st (.commitWorktree cid bid obs mlock dirty vpass)
        { st with
          tip := st.tip + 1
          merged_branches := bid :: st.merged_branches }
  | release (st : MergeQueueState) (cid : Nat)
      (h_own : st.queue_owner = some cid) :
      MergeStep st (.releaseQueue cid) { st with queue_owner := none }

/-- Multi-step reachability on the worktree merge queue. -/
inductive MergeReachable : MergeQueueState → MergeQueueState → Prop where
  | refl (st : MergeQueueState) : MergeReachable st st
  | step {s1 s2 s3 : MergeQueueState} {a : MergeAction}
      (h_reach : MergeReachable s1 s2)
      (h_step : MergeStep s2 a s3) :
      MergeReachable s1 s3

/-- Linearizability conservation invariant: committed distinct branch count matches branch tip. -/
def MergeLinearizableInv (st : MergeQueueState) : Prop :=
  st.merged_branches.length = st.tip ∧ AllDistinct st.merged_branches

private theorem mergeLinearizable_step {s1 s2 : MergeQueueState} {a : MergeAction}
    (h_inv : MergeLinearizableInv s1) (h_step : MergeStep s1 a s2) :
    MergeLinearizableInv s2 ∧ s1.tip ≤ s2.tip := by
  rcases h_inv with ⟨h_len, h_dist⟩
  cases h_step with
  | acquire cid h_free =>
    exact ⟨⟨h_len, h_dist⟩, Nat.le_refl _⟩
  | commit cid bid obs mlock dirty vpass h_fresh h_ok =>
    exact ⟨⟨by simp [h_len], ⟨h_fresh, h_dist⟩⟩, by dsimp; omega⟩
  | release cid h_own =>
    exact ⟨⟨h_len, h_dist⟩, Nat.le_refl _⟩

private theorem mergeReachable_mono {s1 s2 : MergeQueueState}
    (h_inv1 : MergeLinearizableInv s1) (h_reach : MergeReachable s1 s2) :
    MergeLinearizableInv s2 ∧ s1.tip ≤ s2.tip := by
  induction h_reach with
  | refl => exact ⟨h_inv1, Nat.le_refl _⟩
  | step _ h_step ih =>
    have hs := mergeLinearizable_step ih.1 h_step
    exact ⟨hs.1, Nat.le_trans ih.2 hs.2⟩

/--
Theorem 7: Worktree Merge Queue CAS Linearizability, Branch Uniqueness & Monotonic Tip.
(1) Along any reachable execution `MergeQueueState.init ->* st ->* st'`, every
    merged branch is distinct and preserved (`st.merged_branches.length = st.tip`,
    `AllDistinct st.merged_branches`), and `tip` is monotonically non-decreasing
    (`st.tip ≤ st'.tip`).
(2) Every admitted worktree merge commit holds `merge_queue`, has zero peer
    hard-exclusive lockfile lease, zero dirty conflict, passes verification, and
    matches CAS `observed_base = st.tip`.
-/
theorem thm7_merge_queue_cas_linearizability
    (st st' : MergeQueueState)
    (worker_cid observed_base : Nat)
    (manifest_peer_locked dirty_conflict verify_passed : Bool)
    (h_reach1 : MergeReachable MergeQueueState.init st)
    (h_reach2 : MergeReachable st st') :
    MergeLinearizableInv st ∧
    MergeLinearizableInv st' ∧
    st.tip ≤ st'.tip ∧
    (mergeCommitAdmitted st worker_cid manifest_peer_locked dirty_conflict verify_passed observed_base = true →
      st.queue_owner = some worker_cid ∧
      manifest_peer_locked = false ∧
      dirty_conflict = false ∧
      verify_passed = true ∧
      observed_base = st.tip) := by
  have h_init : MergeLinearizableInv MergeQueueState.init := ⟨rfl, trivial⟩
  have hm1 := mergeReachable_mono h_init h_reach1
  have hm2 := mergeReachable_mono hm1.1 h_reach2
  refine ⟨hm1.1, hm2.1, hm2.2, ?_⟩
  intro h_adm
  unfold mergeCommitAdmitted at h_adm
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h_adm
  rcases h_adm with ⟨⟨⟨⟨h_q, h_m⟩, h_d⟩, h_v⟩, h_cas⟩
  exact ⟨h_q, h_m, h_d, h_v, h_cas⟩

/-- Lineage-aware delegated lease state using full string CIDs to model exact matching. -/
structure DelegationState where
  is_held : Bool
  owner_cid : String
  delegated_to_cid : Option String
  fencing_token : Nat
  expires_ns : Nat
  deriving DecidableEq, Repr

/-- Exact-CID delegated CAS transfer admission predicate (rejects prefix spoofing). -/
def delegatedTransferAdmitted
    (delegation_on pid_transferable occ_ok : Bool)
    (caller_cid : String)
    (st : DelegationState) : Bool :=
  delegation_on &&
  st.is_held &&
  decide (st.delegated_to_cid = some caller_cid) &&
  pid_transferable &&
  occ_ok

/-- State transition for attempted delegated CAS transfer (atomic commit or rollback). -/
def applyDelegatedTransfer
    (delegation_on pid_transferable occ_ok : Bool)
    (caller_cid : String)
    (new_exp_ns : Nat)
    (explicit_redelegate : Option String)
    (st : DelegationState) : DelegationState :=
  if delegatedTransferAdmitted delegation_on pid_transferable occ_ok caller_cid st then
    { is_held := true
      owner_cid := caller_cid
      delegated_to_cid := explicit_redelegate
      fencing_token := st.fencing_token + 1
      expires_ns := max new_exp_ns st.expires_ns }
  else
    st

/--
Theorem 8: Lineage-Aware Single-Use Delegated CAS Transfer, Exact-CID Match & Rollback Retention.
(1) Every admitted transfer implies delegation is enabled, the resource is held,
    `caller_cid` equals the exact full `delegated_to_cid` string, the parent PID
    is transferable, and SHA-256 OCC passed.
(2) Any caller with `caller_cid ≠ target_cid` (including any strict prefix of
    `target_cid`) is rejected.
(3) Without explicit re-delegation (`explicit_redelegate = none`), post-transfer
    delegation clears to `none` (single-use), strictly increments `fencing_token`,
    preserves monotonic expiry `st.expires_ns <= st'.expires_ns`, and denies ANY
    subsequent transfer retry `∀ next_cid`.
(4) On any rejected transfer (rollback), the original lease remains verbatim.
-/
theorem thm8_delegated_cas_single_use_and_rollback
    (delegation_on pid_transferable occ_ok : Bool)
    (caller_cid target_cid : String)
    (new_exp_ns : Nat)
    (st : DelegationState) :
    (delegatedTransferAdmitted delegation_on pid_transferable occ_ok caller_cid st = true →
      delegation_on = true ∧
      st.is_held = true ∧
      st.delegated_to_cid = some caller_cid ∧
      pid_transferable = true ∧
      occ_ok = true) ∧
    (caller_cid ≠ target_cid →
      delegatedTransferAdmitted delegation_on pid_transferable occ_ok caller_cid
        { st with delegated_to_cid := some target_cid } = false) ∧
    (delegatedTransferAdmitted delegation_on pid_transferable occ_ok caller_cid st = true →
      let st' := applyDelegatedTransfer delegation_on pid_transferable occ_ok caller_cid new_exp_ns none st
      st'.is_held = true ∧
      st'.owner_cid = caller_cid ∧
      st'.delegated_to_cid = none ∧
      st.fencing_token < st'.fencing_token ∧
      st.expires_ns ≤ st'.expires_ns ∧
      (∀ next_cid : String,
        delegatedTransferAdmitted delegation_on pid_transferable occ_ok next_cid st' = false)) ∧
    (delegatedTransferAdmitted delegation_on pid_transferable occ_ok caller_cid st = false →
      applyDelegatedTransfer delegation_on pid_transferable occ_ok caller_cid new_exp_ns none st = st) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h_ok
    unfold delegatedTransferAdmitted at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_ok
    rcases h_ok with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro h_ne
    unfold delegatedTransferAdmitted
    dsimp only
    have h_opt_ne : (some target_cid : Option String) ≠ some caller_cid := by
      intro h_eq
      apply h_ne
      cases h_eq
      rfl
    have h_dec : decide ((some target_cid : Option String) = some caller_cid) = false :=
      decide_eq_false h_opt_ne
    rw [h_dec]
    simp
  · intro h_ok
    dsimp only
    unfold applyDelegatedTransfer
    rw [h_ok]
    simp only [↓reduceIte]
    refine ⟨trivial, trivial, trivial, by omega, Nat.le_max_right new_exp_ns st.expires_ns, ?_⟩
    intro next_cid
    unfold delegatedTransferAdmitted
    simp
  · intro h_fail
    unfold applyDelegatedTransfer
    rw [h_fail]
    rfl

end ConvMeshSpec
