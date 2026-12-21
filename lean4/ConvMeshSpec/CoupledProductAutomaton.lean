/-
ConvMeshSpec/CoupledProductAutomaton.lean
=========================================
Module 6 of 8 (Zero-Mathlib Lean 4 v4.30.0): Composes all four core coordination
subsystems into a single coupled product automaton (`ProductState`, `ProductStep`,
`ProductSafeInv`) and bridges the 14-step single-key write-ahead NATS KV machine
(`NatsRefinement`) into the coupled product automaton:
  1. Multi-resource manifest OCC leases (`manifests : List (Nat × ActiveManifestLease)`
     with distinct resource IDs, per-resource retired lease history, non-zero SHA, strict fencing);
  2. Multi-node bounded clock skew (`ClockWithinSkew`, `safeStopThreshold`) enforced on BOTH
     `merge_queue_owner : Option MergeQueueLease` AND every active manifest lease held by `cid`;
  3. Linearizable worktree merge queue with strict tip-chaining (`CommitsChainStrict`)
     and unforgeable pre-state commit audit records (`CoupledCommitValid`);
  4. Arbitrary-width depth-1 slot forest (`List ChildMode`) with deferred `pending_taint`,
     bounded CAS retries `r_cas`, bidirectional parent taint, and full 14-step simulation
     of `WriteAheadNatsStep` (`thm13e_writeahead_nats_refines_coupled_product`).
-/

import ConvMeshSpec.FencingAndOCC
import ConvMeshSpec.HierarchicalSlotsAndHealth
import ConvMeshSpec.NatsRefinement

namespace ConvMeshSpec

/-- Active manifest OCC lease bound to the shared monotonic fence and skew-safe TTL. -/
structure ActiveManifestLease where
  owner_cid : Nat
  tok : Nat
  acquired_ns : Nat
  expires_ns : Nat
  file_sha : Nat
  deriving DecidableEq, Repr

/-- Retired manifest lease archived on expiry reap (`voluntary = false`) or voluntary release (`true`). -/
structure RetiredManifestLease where
  res_id : Nat
  owner_cid : Nat
  tok : Nat
  expires_ns : Nat
  voluntary : Bool
  deriving DecidableEq, Repr

/-- Bounded-TTL merge-queue lease bound to the shared monotonic fence and skew-safe expiry. -/
structure MergeQueueLease where
  owner_cid : Nat
  fencing_token : Nat
  acquired_ns : Nat
  expires_ns : Nat
  deriving DecidableEq, Repr

/-- Commit audit record capturing exact pre-commit state across all four subsystems. -/
structure CoupledMergeCommit where
  committer_cid : Nat
  manifest_res_id_at_commit : Nat
  queue_fence_at_commit : Nat
  queue_exp_at_commit : Nat
  manifest_tok_at_commit : Nat
  manifest_owner_at_commit : Nat
  manifest_sha_at_commit : Nat
  observed_sha_at_commit : Nat
  commit_base_tip : Nat
  new_tip : Nat
  t_phys_at_commit : Nat
  manifest_exp_at_commit : Nat
  parent_at_commit : ParentMode
  parent_direct_taint_at_commit : Bool
  children_at_commit : List ChildMode
  deriving DecidableEq, Repr

/-- Lookup active manifest lease by resource ID. -/
def lookupManifest : List (Nat × ActiveManifestLease) → Nat → Option ActiveManifestLease
  | [], _ => none
  | (rid, l) :: rest, target => if rid = target then some l else lookupManifest rest target

/-- Remove an active manifest lease by resource ID. -/
def removeManifest : List (Nat × ActiveManifestLease) → Nat → List (Nat × ActiveManifestLease)
  | [], _ => []
  | (rid, l) :: rest, target =>
      if rid = target then removeManifest rest target else (rid, l) :: removeManifest rest target

/-- Update the recorded `file_sha` of an active manifest resource in place. -/
def updateManifestSha : List (Nat × ActiveManifestLease) → Nat → Nat → List (Nat × ActiveManifestLease)
  | [], _, _ => []
  | (rid, l) :: rest, target, new_sha =>
      if rid = target then
        (rid, { l with file_sha := new_sha }) :: updateManifestSha rest target new_sha
      else
        (rid, l) :: updateManifestSha rest target new_sha

/-- Distinctness of resource IDs across the multi-resource active manifest list. -/
def ManifestIdsDistinct : List (Nat × ActiveManifestLease) → Prop
  | [] => True
  | (rid, _) :: rest => (∀ p ∈ rest, p.1 ≠ rid) ∧ ManifestIdsDistinct rest

/-- Computable distinctness validator matching `ManifestIdsDistinct`. -/
def manifestIdsDistinctBool : List (Nat × ActiveManifestLease) → Bool
  | [] => true
  | (rid, _) :: rest => rest.all (fun p => decide (p.1 ≠ rid)) && manifestIdsDistinctBool rest

/-- Computable check that every active manifest lease held by `cid` is strictly inside `safeStopThreshold`. -/
def allOwnerLeasesSafeStop (ms : List (Nat × ActiveManifestLease)) (cid clk_owner delta_clk : Nat) : Bool :=
  ms.all (fun p => !decide (p.2.owner_cid = cid) || decide (clk_owner < safeStopThreshold p.2.expires_ns delta_clk))

/-- Unified 4-subsystem product state composing Multi-Resource Manifest OCC, Clock Skew, Merge Queue, and Slot Forest. -/
structure ProductState where
  delta_clk : Nat
  r_cas : Nat
  t_phys : Nat
  global_fence : Nat
  current_sha : Nat
  manifests : List (Nat × ActiveManifestLease)
  retired_leases : List RetiredManifestLease
  merge_queue_owner : Option MergeQueueLease
  tip : Nat
  commits : List CoupledMergeCommit
  parent : ParentMode
  parent_direct_taint : Bool
  children : List ChildMode
  deriving DecidableEq, Repr

/-- Compatibility projection exposing resource 0's active manifest lease. -/
@[reducible] def ProductState.manifest_lease (st : ProductState) : Option ActiveManifestLease :=
  lookupManifest st.manifests 0

def NoChildTaintedOrPending (xs : List ChildMode) : Prop :=
  ¬ HasTaintedOrPending xs

def HeldChildrenSkewSafe (delta_clk : Nat) (xs : List ChildMode) : Prop :=
  ∀ exp, ChildMode.held exp ∈ xs → 2 * delta_clk < exp

/-- Strict contiguous commit-chain invariant forbidding lost-update duplicate-tip forks. -/
def CommitsChainStrict : Nat → List CoupledMergeCommit → Prop
  | _, [] => True
  | cur_tip, c :: rest =>
      c.new_tip = cur_tip ∧
      c.commit_base_tip + 1 = cur_tip ∧
      CommitsChainStrict c.commit_base_tip rest

/-- Audit predicate enforced on every committed merge record in `st.commits`. -/
def CoupledCommitValid (delta_clk tip_now global_fence_now : Nat) (c : CoupledMergeCommit) : Prop :=
  0 < c.queue_fence_at_commit ∧
  c.queue_fence_at_commit ≤ global_fence_now ∧
  0 < c.manifest_tok_at_commit ∧
  c.manifest_tok_at_commit ≤ global_fence_now ∧
  c.manifest_owner_at_commit = c.committer_cid ∧
  c.manifest_sha_at_commit = c.observed_sha_at_commit ∧
  c.new_tip = c.commit_base_tip + 1 ∧
  c.new_tip ≤ tip_now ∧
  c.t_phys_at_commit + delta_clk < c.manifest_exp_at_commit ∧
  c.t_phys_at_commit + delta_clk < c.queue_exp_at_commit ∧
  c.parent_at_commit ≠ .tainted_recovery ∧
  c.parent_at_commit ≠ .exclusive_drain ∧
  c.parent_direct_taint_at_commit = false ∧
  NoChildTaintedOrPending c.children_at_commit

/-- Joint inductive safety invariant composing all four protocol subsystems across multiple manifest resources. -/
def ProductSafeInv (st : ProductState) : Prop :=
  (0 < st.current_sha) ∧
  ManifestIdsDistinct st.manifests ∧
  (∀ p ∈ st.manifests,
    0 < p.2.tok ∧ p.2.tok ≤ st.global_fence ∧ 0 < p.2.file_sha ∧
    2 * st.delta_clk < p.2.expires_ns - p.2.acquired_ns ∧
    ∀ r ∈ st.retired_leases, r.res_id = p.1 → r.tok < p.2.tok) ∧
  (∀ r ∈ st.retired_leases,
    0 < r.tok ∧ r.tok ≤ st.global_fence ∧
    (r.voluntary = false → r.expires_ns ≤ st.t_phys + st.delta_clk)) ∧
  (∀ mq, st.merge_queue_owner = some mq →
    0 < mq.fencing_token ∧ mq.fencing_token ≤ st.global_fence ∧
    2 * st.delta_clk < mq.expires_ns - mq.acquired_ns) ∧
  (∀ c ∈ st.commits, CoupledCommitValid st.delta_clk st.tip st.global_fence c) ∧
  CommitsChainStrict st.tip st.commits ∧
  (st.parent = .exclusive_drain → AllClean st.children ∧ st.parent_direct_taint = false) ∧
  (st.parent = .tainted_recovery ↔ st.parent_direct_taint = true) ∧
  ChildrenCasBounded st.r_cas st.children ∧
  HeldChildrenSkewSafe st.delta_clk st.children ∧
  (HasTaintedOrPending st.children → st.parent ≠ .exclusive_drain) ∧
  (HasHeld st.children → st.parent ≠ .exclusive_drain) ∧
  (st.parent = .clean_free → AllClean st.children ∧ st.parent_direct_taint = false)

theorem lookupManifest_none_mem {ms : List (Nat × ActiveManifestLease)} {rid : Nat}
    (h_none : lookupManifest ms rid = none) :
    ∀ p ∈ ms, p.1 ≠ rid := by
  induction ms with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨r, l⟩
    unfold lookupManifest at h_none
    by_cases heq : r = rid
    · simp [heq] at h_none
    · simp [heq] at h_none
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact heq
      · exact ih h_none p htl

theorem lookupManifest_some_mem {ms : List (Nat × ActiveManifestLease)} {rid : Nat} {l : ActiveManifestLease}
    (h_some : lookupManifest ms rid = some l) :
    (rid, l) ∈ ms := by
  induction ms with
  | nil => simp [lookupManifest] at h_some
  | cons hd tl ih =>
    rcases hd with ⟨r, l0⟩
    unfold lookupManifest at h_some
    by_cases heq : r = rid
    · simp [heq] at h_some
      subst heq; subst h_some
      exact List.mem_cons_self
    · simp [heq] at h_some
      exact List.mem_cons_of_mem _ (ih h_some)

theorem mem_removeManifest {ms : List (Nat × ActiveManifestLease)} {rid : Nat} {p : Nat × ActiveManifestLease}
    (hm : p ∈ removeManifest ms rid) :
    p ∈ ms ∧ p.1 ≠ rid := by
  induction ms with
  | nil => simp [removeManifest] at hm
  | cons hd tl ih =>
    rcases hd with ⟨r, l⟩
    unfold removeManifest at hm
    by_cases heq : r = rid
    · simp [heq] at hm
      have hres := ih hm
      exact ⟨List.mem_cons_of_mem _ hres.1, hres.2⟩
    · simp [heq] at hm
      rcases hm with rfl | htl
      · exact ⟨List.mem_cons_self, heq⟩
      · have hres := ih htl
        exact ⟨List.mem_cons_of_mem _ hres.1, hres.2⟩

theorem manifestIdsDistinct_remove {ms : List (Nat × ActiveManifestLease)} {rid : Nat}
    (hd : ManifestIdsDistinct ms) :
    ManifestIdsDistinct (removeManifest ms rid) := by
  induction ms with
  | nil => trivial
  | cons h tl ih =>
    rcases h with ⟨r, l⟩
    rcases hd with ⟨h_neq, h_tl⟩
    unfold removeManifest
    by_cases heq : r = rid
    · simp [heq]; exact ih h_tl
    · simp [heq]
      refine ⟨?_, ih h_tl⟩
      intro p hp
      exact h_neq p (mem_removeManifest hp).1

theorem mem_updateManifestSha {ms : List (Nat × ActiveManifestLease)} {rid new_sha : Nat} {p : Nat × ActiveManifestLease}
    (hm : p ∈ updateManifestSha ms rid new_sha) :
    (p.1 = rid ∧ ∃ l, (rid, l) ∈ ms ∧ p.2 = { l with file_sha := new_sha }) ∨
    (p.1 ≠ rid ∧ p ∈ ms) := by
  induction ms with
  | nil => simp [updateManifestSha] at hm
  | cons hd tl ih =>
    rcases hd with ⟨r, l0⟩
    unfold updateManifestSha at hm
    by_cases heq : r = rid
    · simp [heq] at hm
      rcases hm with rfl | htl
      · exact Or.inl ⟨rfl, l0, by rw [← heq]; exact List.mem_cons_self, rfl⟩
      · rcases ih htl with ⟨hp1, l1, hmem1, hp2⟩ | ⟨hne, hmem⟩
        · exact Or.inl ⟨hp1, l1, List.mem_cons_of_mem _ hmem1, hp2⟩
        · exact Or.inr ⟨hne, List.mem_cons_of_mem _ hmem⟩
    · simp [heq] at hm
      rcases hm with rfl | htl
      · exact Or.inr ⟨heq, List.mem_cons_self⟩
      · rcases ih htl with ⟨hp1, l1, hmem1, hp2⟩ | ⟨hne, hmem⟩
        · exact Or.inl ⟨hp1, l1, List.mem_cons_of_mem _ hmem1, hp2⟩
        · exact Or.inr ⟨hne, List.mem_cons_of_mem _ hmem⟩

theorem manifestIdsDistinct_update {ms : List (Nat × ActiveManifestLease)} {rid new_sha : Nat}
    (hd : ManifestIdsDistinct ms) :
    ManifestIdsDistinct (updateManifestSha ms rid new_sha) := by
  induction ms with
  | nil => trivial
  | cons h tl ih =>
    rcases h with ⟨r, l0⟩
    rcases hd with ⟨h_neq, h_tl⟩
    unfold updateManifestSha
    by_cases heq : r = rid
    · subst heq
      simp
      refine ⟨?_, ih h_tl⟩
      intro p hp
      rcases mem_updateManifestSha hp with ⟨hp1, l1, hmem1, _⟩ | ⟨_, hmem⟩
      · have hn := h_neq (r, l1) hmem1; rw [hp1]; exact hn
      · exact h_neq p hmem
    · simp [heq]
      refine ⟨?_, ih h_tl⟩
      intro p hp
      rcases mem_updateManifestSha hp with ⟨hp1, l1, hmem1, _⟩ | ⟨_, hmem⟩
      · have hn := h_neq (rid, l1) hmem1; rw [hp1]; exact hn
      · exact h_neq p hmem

theorem manifestIdsDistinctBool_iff (ms : List (Nat × ActiveManifestLease)) :
    manifestIdsDistinctBool ms = true ↔ ManifestIdsDistinct ms := by
  induction ms with
  | nil => simp [manifestIdsDistinctBool, ManifestIdsDistinct]
  | cons hd tl ih =>
    rcases hd with ⟨r, l⟩
    simp [manifestIdsDistinctBool, ManifestIdsDistinct, Bool.and_eq_true, List.all_eq_true, ih]

theorem allOwnerLeasesSafeStop_iff (ms : List (Nat × ActiveManifestLease)) (cid clk_owner delta_clk : Nat) :
    allOwnerLeasesSafeStop ms cid clk_owner delta_clk = true ↔
      ∀ rid2 l2, (rid2, l2) ∈ ms → l2.owner_cid = cid → clk_owner < safeStopThreshold l2.expires_ns delta_clk := by
  unfold allOwnerLeasesSafeStop
  constructor
  · intro h rid2 l2 hm hown
    have hp := (List.all_eq_true.mp h) (rid2, l2) hm
    simp [hown] at hp
    exact hp
  · intro h
    apply List.all_eq_true.mpr
    intro p hp
    rcases p with ⟨rid2, l2⟩
    by_cases hown : l2.owner_cid = cid
    · have hlt := h rid2 l2 hp hown
      simp [hown, hlt]
    · simp [hown]

/-- Coupled 4-subsystem transition relation with multi-resource manifests, skew-bounded merge queue, and slot forest. -/
inductive ProductStep : ProductState → ProductState → Prop where
  | advance_phys_clock (st : ProductState) (dt : Nat) :
      ProductStep st { st with t_phys := st.t_phys + dt }
  | tick_global_fence (st : ProductState) :
      ProductStep st { st with global_fence := st.global_fence + 1 }
  | claim_manifest (st : ProductState) (res_id cid clk_owner ttl_ns : Nat)
      (h_none : lookupManifest st.manifests res_id = none)
      (h_skew : ClockWithinSkew st.t_phys clk_owner st.delta_clk)
      (h_ttl_skew : 2 * st.delta_clk < ttl_ns) :
      ProductStep st {
        st with
        global_fence := st.global_fence + 1
        manifests := (res_id, {
          owner_cid := cid
          tok := st.global_fence + 1
          acquired_ns := clk_owner
          expires_ns := clk_owner + ttl_ns
          file_sha := st.current_sha
        }) :: st.manifests
      }
  | release_manifest (st : ProductState) (res_id : Nat) (l : ActiveManifestLease) (cid ptok : Nat)
      (h_some : lookupManifest st.manifests res_id = some l)
      (h_owner : l.owner_cid = cid)
      (h_tok_pos : 0 < ptok)
      (h_tok_eq : l.tok = ptok) :
      ProductStep st {
        st with
        manifests := removeManifest st.manifests res_id
        retired_leases := { res_id := res_id, owner_cid := l.owner_cid, tok := l.tok, expires_ns := l.expires_ns, voluntary := true } :: st.retired_leases
      }
  | reap_expired_manifest (st : ProductState) (res_id : Nat) (l : ActiveManifestLease) (clk_peer : Nat)
      (h_some : lookupManifest st.manifests res_id = some l)
      (h_skew : ClockWithinSkew st.t_phys clk_peer st.delta_clk)
      (h_expired : l.expires_ns ≤ clk_peer) :
      ProductStep st {
        st with
        manifests := removeManifest st.manifests res_id
        retired_leases := { res_id := res_id, owner_cid := l.owner_cid, tok := l.tok, expires_ns := l.expires_ns, voluntary := false } :: st.retired_leases
      }
  | acquire_merge_queue (st : ProductState) (cid clk_owner ttl_ns : Nat)
      (h_none : st.merge_queue_owner = none)
      (h_skew : ClockWithinSkew st.t_phys clk_owner st.delta_clk)
      (h_ttl_skew : 2 * st.delta_clk < ttl_ns) :
      ProductStep st {
        st with
        global_fence := st.global_fence + 1
        merge_queue_owner := some {
          owner_cid := cid
          fencing_token := st.global_fence + 1
          acquired_ns := clk_owner
          expires_ns := clk_owner + ttl_ns
        }
      }
  | release_merge_queue (st : ProductState) (mq : MergeQueueLease) (cid : Nat)
      (h_some : st.merge_queue_owner = some mq)
      (h_owner : mq.owner_cid = cid) :
      ProductStep st { st with merge_queue_owner := none }
  | reap_expired_merge_queue (st : ProductState) (mq : MergeQueueLease) (clk_peer : Nat)
      (h_some : st.merge_queue_owner = some mq)
      (h_skew : ClockWithinSkew st.t_phys clk_peer st.delta_clk)
      (h_expired : mq.expires_ns ≤ clk_peer) :
      ProductStep st { st with merge_queue_owner := none }
  | coupled_merge_commit (st : ProductState) (mq : MergeQueueLease) (res_id : Nat) (l : ActiveManifestLease)
      (cid presented_tok observed_base new_sha clk_owner : Nat)
      (h_mq : st.merge_queue_owner = some mq)
      (h_mq_owner : mq.owner_cid = cid)
      (h_ml : lookupManifest st.manifests res_id = some l)
      (h_owner_match : l.owner_cid = cid)
      (h_tok_pos : 0 < presented_tok)
      (h_tok_eq : l.tok = presented_tok)
      (h_sha_occ : l.file_sha = st.current_sha)
      (h_new_sha_pos : 0 < new_sha)
      (h_base_cas : observed_base = st.tip)
      (h_skew : ClockWithinSkew st.t_phys clk_owner st.delta_clk)
      (h_mq_safe_stop : clk_owner < safeStopThreshold mq.expires_ns st.delta_clk)
      (h_all_ml_safe_stop : ∀ rid2 l2, (rid2, l2) ∈ st.manifests → l2.owner_cid = cid →
        clk_owner < safeStopThreshold l2.expires_ns st.delta_clk)
      (h_parent_not_tainted : st.parent ≠ .tainted_recovery)
      (h_parent_not_drain : st.parent ≠ .exclusive_drain)
      (h_no_direct_taint : st.parent_direct_taint = false)
      (h_no_child_taint : NoChildTaintedOrPending st.children) :
      ProductStep st {
        st with
        current_sha := new_sha
        manifests := updateManifestSha st.manifests res_id new_sha
        tip := observed_base + 1
        commits := {
          committer_cid := cid
          manifest_res_id_at_commit := res_id
          queue_fence_at_commit := mq.fencing_token
          queue_exp_at_commit := mq.expires_ns
          manifest_tok_at_commit := presented_tok
          manifest_owner_at_commit := l.owner_cid
          manifest_sha_at_commit := l.file_sha
          observed_sha_at_commit := st.current_sha
          commit_base_tip := observed_base
          new_tip := observed_base + 1
          t_phys_at_commit := st.t_phys
          manifest_exp_at_commit := l.expires_ns
          parent_at_commit := st.parent
          parent_direct_taint_at_commit := st.parent_direct_taint
          children_at_commit := st.children
        } :: st.commits
      }
  | claim_child (st : ProductState) (idx clk_owner ttl_ns : Nat)
      (h_parent_ok : st.parent = .clean_free ∨ st.parent = .shared_parent)
      (h_no_dir : st.parent_direct_taint = false)
      (h_get : st.children[idx]? = some .clean_free)
      (h_skew : ClockWithinSkew st.t_phys clk_owner st.delta_clk)
      (h_ttl_skew : 2 * st.delta_clk < ttl_ns) :
      ProductStep st {
        st with
        global_fence := st.global_fence + 1
        parent := .shared_parent
        children := setAt st.children idx (.held (clk_owner + ttl_ns))
      }
  | release_child (st : ProductState) (idx exp : Nat)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.held exp)) :
      ProductStep st { st with children := setAt st.children idx .clean_free }
  | release_child_dirty_stage_pending (st : ProductState) (idx exp : Nat)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.held exp)) :
      ProductStep st { st with children := setAt st.children idx (.pending_taint st.r_cas) }
  | release_shared_parent (st : ProductState)
      (h_sp : st.parent = .shared_parent)
      (h_no_dir : st.parent_direct_taint = false)
      (h_all_clean : AllClean st.children) :
      ProductStep st { st with parent := .clean_free }
  | reap_child_stage_pending (st : ProductState) (idx exp clk_peer : Nat)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.held exp))
      (h_skew : ClockWithinSkew st.t_phys clk_peer st.delta_clk)
      (h_expired : exp ≤ clk_peer) :
      ProductStep st { st with children := setAt st.children idx (.pending_taint st.r_cas) }
  | reconcile_cas_conflict (st : ProductState) (idx rem : Nat)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.pending_taint rem))
      (h_pos : 0 < rem) :
      ProductStep st { st with children := setAt st.children idx (.pending_taint (rem - 1)) }
  | reconcile_pending_child (st : ProductState) (idx rem : Nat)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.pending_taint rem)) :
      ProductStep st {
        st with
        parent := .tainted_recovery
        parent_direct_taint := true
        children := setAt st.children idx .tainted_recovery
      }
  | recover_tainted_child (st : ProductState) (idx : Nat)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some .tainted_recovery) :
      ProductStep st { st with children := setAt st.children idx .clean_free }
  | clear_parent_taint (st : ProductState)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_dir : st.parent_direct_taint = true)
      (h_all_clean : AllClean st.children) :
      ProductStep st { st with parent := .clean_free, parent_direct_taint := false }
  | admit_exclusive_drain (st : ProductState)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_nt : st.parent ≠ .tainted_recovery)
      (h_all_clean : AllClean st.children)
      (h_no_dir : st.parent_direct_taint = false) :
      ProductStep st { st with global_fence := st.global_fence + 1, parent := .exclusive_drain }
  | release_exclusive_drain (st : ProductState)
      (h_ed : st.parent = .exclusive_drain)
      (h_all_clean : AllClean st.children)
      (h_no_dir : st.parent_direct_taint = false) :
      ProductStep st { st with parent := .clean_free }
  | release_exclusive_drain_tainted (st : ProductState)
      (h_ed : st.parent = .exclusive_drain)
      (h_all_clean : AllClean st.children)
      (h_no_dir : st.parent_direct_taint = false) :
      ProductStep st {
        st with
        global_fence := st.global_fence + 1
        parent := .tainted_recovery
        parent_direct_taint := true
      }

inductive ProductStar : ProductState → ProductState → Prop where
  | refl (st : ProductState) : ProductStar st st
  | step {s0 s1 s2 : ProductState} : ProductStep s0 s1 → ProductStar s1 s2 → ProductStar s0 s2

theorem productStar_trans {s0 s1 s2 : ProductState}
    (h1 : ProductStar s0 s1) (h2 : ProductStar s1 s2) : ProductStar s0 s2 := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact ProductStar.step hs (ih h2)

/-- Deliberately uncoupled merge-commit transition dropping only the cross-subsystem child-taint barrier. -/
inductive UncoupledMergeCommitStep : ProductState → ProductState → Prop where
  | commit_dropping_only_child_taint (st : ProductState) (mq : MergeQueueLease) (res_id : Nat) (l : ActiveManifestLease)
      (cid ptok obase nsha clk_owner : Nat)
      (h_mq : st.merge_queue_owner = some mq)
      (h_mq_owner : mq.owner_cid = cid)
      (h_ml : lookupManifest st.manifests res_id = some l)
      (h_owner : l.owner_cid = cid)
      (h_tok_pos : 0 < ptok)
      (h_tok_eq : l.tok = ptok)
      (h_sha_occ : l.file_sha = st.current_sha)
      (h_nsha : 0 < nsha)
      (h_base : obase = st.tip)
      (h_sk : ClockWithinSkew st.t_phys clk_owner st.delta_clk)
      (h_mq_ss : clk_owner < safeStopThreshold mq.expires_ns st.delta_clk)
      (h_all_ml_ss : ∀ rid2 l2, (rid2, l2) ∈ st.manifests → l2.owner_cid = cid →
        clk_owner < safeStopThreshold l2.expires_ns st.delta_clk)
      (h_pnt : st.parent ≠ .tainted_recovery)
      (h_pnd : st.parent ≠ .exclusive_drain)
      (h_ndir : st.parent_direct_taint = false) :
      UncoupledMergeCommitStep st {
        st with
        current_sha := nsha
        manifests := updateManifestSha st.manifests res_id nsha
        tip := obase + 1
        commits := {
          committer_cid := cid
          manifest_res_id_at_commit := res_id
          queue_fence_at_commit := mq.fencing_token
          queue_exp_at_commit := mq.expires_ns
          manifest_tok_at_commit := ptok
          manifest_owner_at_commit := l.owner_cid
          manifest_sha_at_commit := l.file_sha
          observed_sha_at_commit := st.current_sha
          commit_base_tip := obase
          new_tip := obase + 1
          t_phys_at_commit := st.t_phys
          manifest_exp_at_commit := l.expires_ns
          parent_at_commit := st.parent
          parent_direct_taint_at_commit := st.parent_direct_taint
          children_at_commit := st.children
        } :: st.commits
      }

private theorem commit_valid_weaken {delta_clk t1 t2 gf1 gf2 : Nat} {c : CoupledMergeCommit}
    (hc : CoupledCommitValid delta_clk t1 gf1 c) (ht : t1 ≤ t2) (hgf : gf1 ≤ gf2) :
    CoupledCommitValid delta_clk t2 gf2 c := by
  rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h1, Nat.le_trans h2 hgf, h3, Nat.le_trans h4 hgf, h5, h6, h7, Nat.le_trans h8 ht, h9, h10, h11, h12, h13, h14⟩

theorem product_step_preserves_inv_and_mono {st st' : ProductState}
    (h_inv : ProductSafeInv st) (h_step : ProductStep st st') :
    ProductSafeInv st' ∧ st.global_fence ≤ st'.global_fence ∧ st.t_phys ≤ st'.t_phys := by
  rcases h_inv with ⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩
  cases h_step with
  | advance_phys_clock dt =>
    refine ⟨⟨h_sha, h_dist, h_ml, ?_, h_mq, h_cm, h_ch, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩,
      Nat.le_refl _, by dsimp; omega⟩
    intro r hr; have hrt := h_ret r hr
    refine ⟨hrt.1, hrt.2.1, fun hv => by have hle := hrt.2.2 hv; dsimp; omega⟩
  | tick_global_fence =>
    refine ⟨⟨h_sha, h_dist, ?_, ?_, ?_, ?_, h_ch, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩,
      by dsimp; omega, Nat.le_refl _⟩
    · intro p hp; have hli := h_ml p hp
      exact ⟨hli.1, by dsimp; omega, hli.2.2.1, hli.2.2.2.1, hli.2.2.2.2⟩
    · intro r hr; have hrt := h_ret r hr; exact ⟨hrt.1, by dsimp; omega, hrt.2.2⟩
    · intro mq hq; have hqi := h_mq mq hq; exact ⟨hqi.1, by dsimp; omega, hqi.2.2⟩
    · intro c hc; exact commit_valid_weaken (h_cm c hc) (Nat.le_refl _) (by dsimp; omega)
  | claim_manifest res_id cid clk_owner ttl_ns h_none _ h_ttl_skew =>
    refine ⟨⟨h_sha, ⟨lookupManifest_none_mem h_none, h_dist⟩, ?_, ?_, ?_, ?_, h_ch, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩,
      by dsimp; omega, Nat.le_refl _⟩
    · intro p hp; dsimp at hp
      rcases List.mem_cons.mp hp with rfl | hin
      · refine ⟨by dsimp; omega, Nat.le_refl _, h_sha, by dsimp; omega, ?_⟩
        intro r hr _; have hrt := h_ret r hr; dsimp; omega
      · have hli := h_ml p hin
        exact ⟨hli.1, by dsimp; omega, hli.2.2.1, hli.2.2.2.1, hli.2.2.2.2⟩
    · intro r hr; have hrt := h_ret r hr; exact ⟨hrt.1, by dsimp; omega, hrt.2.2⟩
    · intro mq hq; have hqi := h_mq mq hq; exact ⟨hqi.1, by dsimp; omega, hqi.2.2⟩
    · intro c hc; exact commit_valid_weaken (h_cm c hc) (Nat.le_refl _) (by dsimp; omega)
  | release_manifest res_id l cid ptok h_some _ _ _ =>
    have hl := h_ml (res_id, l) (lookupManifest_some_mem h_some)
    refine ⟨⟨h_sha, manifestIdsDistinct_remove h_dist, ?_, ?_, h_mq, h_cm, h_ch, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩,
      Nat.le_refl _, Nat.le_refl _⟩
    · intro p hp
      have hmr := mem_removeManifest hp
      have hli := h_ml p hmr.1
      refine ⟨hli.1, hli.2.1, hli.2.2.1, hli.2.2.2.1, ?_⟩
      intro r hr hreq
      dsimp at hr
      rcases List.mem_cons.mp hr with rfl | hin
      · exact False.elim (hmr.2 hreq.symm)
      · exact hli.2.2.2.2 r hin hreq
    · intro r hr; dsimp at hr
      rcases List.mem_cons.mp hr with rfl | hin
      · exact ⟨hl.1, hl.2.1, fun hv => by cases hv⟩
      · exact h_ret r hin
  | reap_expired_manifest res_id l clk_peer h_some h_skew h_expired =>
    have hl := h_ml (res_id, l) (lookupManifest_some_mem h_some)
    rcases h_skew with ⟨hsk1, hsk2⟩
    refine ⟨⟨h_sha, manifestIdsDistinct_remove h_dist, ?_, ?_, h_mq, h_cm, h_ch, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩,
      Nat.le_refl _, Nat.le_refl _⟩
    · intro p hp
      have hmr := mem_removeManifest hp
      have hli := h_ml p hmr.1
      refine ⟨hli.1, hli.2.1, hli.2.2.1, hli.2.2.2.1, ?_⟩
      intro r hr hreq
      dsimp at hr
      rcases List.mem_cons.mp hr with rfl | hin
      · exact False.elim (hmr.2 hreq.symm)
      · exact hli.2.2.2.2 r hin hreq
    · intro r hr; dsimp at hr
      rcases List.mem_cons.mp hr with rfl | hin
      · exact ⟨hl.1, hl.2.1, fun _ => by dsimp; omega⟩
      · exact h_ret r hin
  | acquire_merge_queue cid clk_owner ttl_ns _ _ h_ttl_skew =>
    refine ⟨⟨h_sha, h_dist, ?_, ?_, ?_, ?_, h_ch, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩,
      by dsimp; omega, Nat.le_refl _⟩
    · intro p hp; have hli := h_ml p hp
      exact ⟨hli.1, by dsimp; omega, hli.2.2.1, hli.2.2.2.1, hli.2.2.2.2⟩
    · intro r hr; have hrt := h_ret r hr; exact ⟨hrt.1, by dsimp; omega, hrt.2.2⟩
    · intro mq hq; dsimp at hq; injection hq with heq; subst heq
      exact ⟨by dsimp; omega, Nat.le_refl _, by dsimp; omega⟩
    · intro c hc; exact commit_valid_weaken (h_cm c hc) (Nat.le_refl _) (by dsimp; omega)
  | release_merge_queue mq cid _ _ =>
    refine ⟨⟨h_sha, h_dist, h_ml, h_ret, ?_, h_cm, h_ch, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩,
      Nat.le_refl _, Nat.le_refl _⟩
    intro _ h2; dsimp at h2; cases h2
  | reap_expired_merge_queue mq clk_peer _ _ _ =>
    refine ⟨⟨h_sha, h_dist, h_ml, h_ret, ?_, h_cm, h_ch, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩,
      Nat.le_refl _, Nat.le_refl _⟩
    intro _ h2; dsimp at h2; cases h2
  | coupled_merge_commit mq res_id l cid ptok obase nsha clk_owner h_q h_qown h_l h_own h_tp_pos h_tok_eq h_sha_occ h_nsha h_base h_sk h_mq_ss h_all_ss h_pnt h_pnd h_ndir h_nct =>
    have h_l_mem := lookupManifest_some_mem h_l
    have hl := h_ml (res_id, l) h_l_mem
    have hq := h_mq mq h_q
    have h_l_ss := h_all_ss res_id l h_l_mem h_own
    rcases h_sk with ⟨hsk1, hsk2⟩
    unfold safeStopThreshold at h_mq_ss h_l_ss
    refine ⟨⟨h_nsha, manifestIdsDistinct_update h_dist, ?_, h_ret, h_mq, ?_, ?_, h_dr, h_tr, h_cb, h_hs, h_tp, h_hh, h_cf⟩,
      Nat.le_refl _, Nat.le_refl _⟩
    · intro p hp
      rcases mem_updateManifestSha hp with ⟨hp1, l1, hmem1, hp2⟩ | ⟨_, hmem⟩
      · have hl1 := h_ml (res_id, l1) hmem1
        rw [hp1, hp2]
        exact ⟨hl1.1, hl1.2.1, h_nsha, hl1.2.2.2.1, hl1.2.2.2.2⟩
      · exact h_ml p hmem
    · intro c hc; dsimp at hc
      rcases List.mem_cons.mp hc with rfl | hin
      · refine ⟨hq.1, hq.2.1, h_tp_pos, ?_, h_own, h_sha_occ, rfl, by dsimp; omega, ?_, ?_, h_pnt, h_pnd, h_ndir, h_nct⟩
        · rw [← h_tok_eq]; exact hl.2.1
        · dsimp; omega
        · dsimp; omega
      · exact commit_valid_weaken (h_cm c hin) (by dsimp; omega) (Nat.le_refl _)
    · dsimp [CommitsChainStrict]; refine ⟨rfl, rfl, ?_⟩; rw [h_base]; exact h_ch
  | claim_child idx clk_owner ttl_ns _ h_ndir _ _ h_ttl_skew =>
    have hsp_nd : ParentMode.shared_parent ≠ .exclusive_drain := by decide
    have hcb' : ChildrenCasBounded st.r_cas (setAt st.children idx (.held (clk_owner + ttl_ns))) := by
      intro rem hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_cb rem hin
    have hhs' : HeldChildrenSkewSafe st.delta_clk (setAt st.children idx (.held (clk_owner + ttl_ns))) := by
      intro exp hm; rcases mem_setAt_cases hm with heq | hin
      · injection heq with hexp; subst hexp; omega
      · exact h_hs exp hin
    have htr' : ParentMode.shared_parent = .tainted_recovery ↔ st.parent_direct_taint = true := by
      constructor <;> (intro h; first | cases h | (rw [h_ndir] at h; cases h))
    refine ⟨⟨h_sha, h_dist, ?_, ?_, ?_, ?_, h_ch, fun h => False.elim (hsp_nd h), htr', hcb', hhs', fun _ => hsp_nd, fun _ => hsp_nd, (fun h => by cases h)⟩, by dsimp; omega, Nat.le_refl _⟩
    · intro p hp; have hli := h_ml p hp; exact ⟨hli.1, by dsimp; omega, hli.2.2.1, hli.2.2.2.1, hli.2.2.2.2⟩
    · intro r hr; have hrt := h_ret r hr; exact ⟨hrt.1, by dsimp; omega, hrt.2.2⟩
    · intro mq hq; have hqi := h_mq mq hq; exact ⟨hqi.1, by dsimp; omega, hqi.2.2⟩
    · intro c hc; exact commit_valid_weaken (h_cm c hc) (Nat.le_refl _) (by dsimp; omega)
  | release_child idx exp h_nd h_get =>
    have hcb' : ChildrenCasBounded st.r_cas (setAt st.children idx .clean_free) := by
      intro rem hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_cb rem hin
    have hhs' : HeldChildrenSkewSafe st.delta_clk (setAt st.children idx .clean_free) := by
      intro e hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_hs e hin
    have hcf' : st.parent = .clean_free → AllClean (setAt st.children idx .clean_free) ∧ st.parent_direct_taint = false := by
      intro hpcf; have hbad := (h_cf hpcf).1 _ (List.mem_of_getElem? h_get); cases hbad
    exact ⟨⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, fun h => False.elim (h_nd h), h_tr, hcb', hhs', fun _ => h_nd, fun _ => h_nd, hcf'⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  | release_child_dirty_stage_pending idx exp h_nd h_get =>
    have hcb' : ChildrenCasBounded st.r_cas (setAt st.children idx (.pending_taint st.r_cas)) := by
      intro rem hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq; exact Nat.le_refl _
      · exact h_cb rem hin
    have hhs' : HeldChildrenSkewSafe st.delta_clk (setAt st.children idx (.pending_taint st.r_cas)) := by
      intro e hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_hs e hin
    have hcf' : st.parent = .clean_free → AllClean (setAt st.children idx (.pending_taint st.r_cas)) ∧ st.parent_direct_taint = false := by
      intro hpcf; have hbad := (h_cf hpcf).1 _ (List.mem_of_getElem? h_get); cases hbad
    exact ⟨⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, fun h => False.elim (h_nd h), h_tr, hcb', hhs', fun _ => h_nd, fun _ => h_nd, hcf'⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  | release_shared_parent _ h_ndir h_all_clean =>
    have hcf_nd : ParentMode.clean_free ≠ .exclusive_drain := by decide
    have htr' : ParentMode.clean_free = .tainted_recovery ↔ st.parent_direct_taint = true := by
      constructor <;> (intro h; first | cases h | (rw [h_ndir] at h; cases h))
    exact ⟨⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, fun h => False.elim (hcf_nd h), htr', h_cb, h_hs, fun _ => hcf_nd, fun _ => hcf_nd, fun _ => ⟨h_all_clean, h_ndir⟩⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  | reap_child_stage_pending idx exp clk_peer h_nd h_get _ _ =>
    have hcb' : ChildrenCasBounded st.r_cas (setAt st.children idx (.pending_taint st.r_cas)) := by
      intro rem hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq; exact Nat.le_refl _
      · exact h_cb rem hin
    have hhs' : HeldChildrenSkewSafe st.delta_clk (setAt st.children idx (.pending_taint st.r_cas)) := by
      intro e hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_hs e hin
    have hcf' : st.parent = .clean_free → AllClean (setAt st.children idx (.pending_taint st.r_cas)) ∧ st.parent_direct_taint = false := by
      intro hpcf; have hbad := (h_cf hpcf).1 _ (List.mem_of_getElem? h_get); cases hbad
    exact ⟨⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, fun h => False.elim (h_nd h), h_tr, hcb', hhs', fun _ => h_nd, fun _ => h_nd, hcf'⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  | reconcile_cas_conflict idx rem h_nd h_get _ =>
    have h_rem_le : rem ≤ st.r_cas := h_cb rem (List.mem_of_getElem? h_get)
    have hcb' : ChildrenCasBounded st.r_cas (setAt st.children idx (.pending_taint (rem - 1))) := by
      intro r2 hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq; omega
      · exact h_cb r2 hin
    have hhs' : HeldChildrenSkewSafe st.delta_clk (setAt st.children idx (.pending_taint (rem - 1))) := by
      intro e hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_hs e hin
    have hcf' : st.parent = .clean_free → AllClean (setAt st.children idx (.pending_taint (rem - 1))) ∧ st.parent_direct_taint = false := by
      intro hpcf; have hbad := (h_cf hpcf).1 _ (List.mem_of_getElem? h_get); cases hbad
    exact ⟨⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, fun h => False.elim (h_nd h), h_tr, hcb', hhs', fun _ => h_nd, fun _ => h_nd, hcf'⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  | reconcile_pending_child idx rem _ _ =>
    have htr_nd : ParentMode.tainted_recovery ≠ .exclusive_drain := by decide
    have hcb' : ChildrenCasBounded st.r_cas (setAt st.children idx .tainted_recovery) := by
      intro r2 hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_cb r2 hin
    have hhs' : HeldChildrenSkewSafe st.delta_clk (setAt st.children idx .tainted_recovery) := by
      intro e hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_hs e hin
    exact ⟨⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, fun h => False.elim (htr_nd h), ⟨fun _ => rfl, fun _ => rfl⟩, hcb', hhs', fun _ => htr_nd, fun _ => htr_nd, (fun h => by cases h)⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  | recover_tainted_child idx h_nd h_get =>
    have hcb' : ChildrenCasBounded st.r_cas (setAt st.children idx .clean_free) := by
      intro r2 hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_cb r2 hin
    have hhs' : HeldChildrenSkewSafe st.delta_clk (setAt st.children idx .clean_free) := by
      intro e hm; rcases mem_setAt_cases hm with heq | hin
      · cases heq
      · exact h_hs e hin
    have hcf' : st.parent = .clean_free → AllClean (setAt st.children idx .clean_free) ∧ st.parent_direct_taint = false := by
      intro hpcf; have hbad := (h_cf hpcf).1 _ (List.mem_of_getElem? h_get); cases hbad
    exact ⟨⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, fun h => False.elim (h_nd h), h_tr, hcb', hhs', fun _ => h_nd, fun _ => h_nd, hcf'⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  | clear_parent_taint _ _ h_all_clean =>
    have hcf_nd : ParentMode.clean_free ≠ .exclusive_drain := by decide
    have htr' : ParentMode.clean_free = .tainted_recovery ↔ false = true := by
      constructor <;> (intro h; cases h)
    exact ⟨⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, fun h => False.elim (hcf_nd h), htr', h_cb, h_hs, fun _ => hcf_nd, fun _ => hcf_nd, fun _ => ⟨h_all_clean, rfl⟩⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  | admit_exclusive_drain _ _ h_all_clean h_no_dir =>
    have htr' : ParentMode.exclusive_drain = .tainted_recovery ↔ st.parent_direct_taint = true := by
      constructor <;> (intro h; first | cases h | (rw [h_no_dir] at h; cases h))
    refine ⟨⟨h_sha, h_dist, ?_, ?_, ?_, ?_, h_ch, fun _ => ⟨h_all_clean, h_no_dir⟩, htr', h_cb, h_hs, ?_, ?_, (fun h => by cases h)⟩, by dsimp; omega, Nat.le_refl _⟩
    · intro p hp; have hli := h_ml p hp; exact ⟨hli.1, by dsimp; omega, hli.2.2.1, hli.2.2.2.1, hli.2.2.2.2⟩
    · intro r hr; have hrt := h_ret r hr; exact ⟨hrt.1, by dsimp; omega, hrt.2.2⟩
    · intro mq hq; have hqi := h_mq mq hq; exact ⟨hqi.1, by dsimp; omega, hqi.2.2⟩
    · intro c hc; exact commit_valid_weaken (h_cm c hc) (Nat.le_refl _) (by dsimp; omega)
    · intro htp; rcases htp with ht | ⟨rem, hp⟩
      · exact False.elim (by have hc := h_all_clean _ ht; cases hc)
      · exact False.elim (by have hc := h_all_clean _ hp; cases hc)
    · intro hh; rcases hh with ⟨exp, hmem⟩
      exact False.elim (by have hc := h_all_clean _ hmem; cases hc)
  | release_exclusive_drain _ h_all_clean h_no_dir =>
    have hcf_nd : ParentMode.clean_free ≠ .exclusive_drain := by decide
    have htr' : ParentMode.clean_free = .tainted_recovery ↔ st.parent_direct_taint = true := by
      constructor <;> (intro h; first | cases h | (rw [h_no_dir] at h; cases h))
    exact ⟨⟨h_sha, h_dist, h_ml, h_ret, h_mq, h_cm, h_ch, fun h => False.elim (hcf_nd h), htr', h_cb, h_hs, fun _ => hcf_nd, fun _ => hcf_nd, fun _ => ⟨h_all_clean, h_no_dir⟩⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  | release_exclusive_drain_tainted _ h_all_clean _ =>
    have htr_nd : ParentMode.tainted_recovery ≠ .exclusive_drain := by decide
    refine ⟨⟨h_sha, h_dist, ?_, ?_, ?_, ?_, h_ch, fun h => False.elim (htr_nd h), ⟨fun _ => rfl, fun _ => rfl⟩, h_cb, h_hs, fun _ => htr_nd, fun _ => htr_nd, (fun h => by cases h)⟩, by dsimp; omega, Nat.le_refl _⟩
    · intro p hp; have hli := h_ml p hp; exact ⟨hli.1, by dsimp; omega, hli.2.2.1, hli.2.2.2.1, hli.2.2.2.2⟩
    · intro r hr; have hrt := h_ret r hr; exact ⟨hrt.1, by dsimp; omega, hrt.2.2⟩
    · intro mq hq; have hqi := h_mq mq hq; exact ⟨hqi.1, by dsimp; omega, hqi.2.2⟩
    · intro c hc; exact commit_valid_weaken (h_cm c hc) (Nat.le_refl _) (by dsimp; omega)

/--
Theorem 13a (Coupled 4-Subsystem Product Automaton Safety Invariance):
Every multi-step trace `ProductStar st0 st1` starting from `ProductSafeInv st0` preserves all four
subsystem invariants simultaneously across arbitrary multi-resource manifest sets, skew-bounded
merge-queue leases, strict tip-chaining commits, and arbitrary-width depth-1 slot forests.
-/
theorem thm13a_coupled_four_subsystem_safety_invariance
    {st0 st1 : ProductState}
    (h_inv0 : ProductSafeInv st0)
    (h_star : ProductStar st0 st1) :
    ProductSafeInv st1 := by
  induction h_star with
  | refl _ => exact h_inv0
  | step hs _ ih => exact ih (product_step_preserves_inv_and_mono h_inv0 hs).1

/--
Theorem 13b (Simultaneous Lease Expiry, Merge Commit & Skewed Peer Exclusion):
Whenever an owner's `coupled_merge_commit` is admitted strictly inside `safeStopThreshold` on
BOTH `merge_queue_owner` AND every active manifest lease held by `cid`:
1. Every skewed peer satisfies `clk_peer < mq.expires_ns` and `clk_peer < l2.expires_ns` for every
   active manifest lease `l2` held by `cid`; no involuntary reap of any of `cid`'s manifests or
   `merge_queue_owner` can fire from `st`.
2. `coupled_merge_commit` succeeds cleanly, preserves `ProductSafeInv`, advances `tip` by `1`, and
   certifies `CoupledCommitValid` across all commits.
-/
theorem thm13b_simultaneous_expiry_merge_skew_exclusion
    (st : ProductState) (mq : MergeQueueLease) (res_id : Nat) (l : ActiveManifestLease)
    (cid ptok obase nsha clk_owner clk_peer : Nat)
    (h_inv : ProductSafeInv st)
    (h_mq : st.merge_queue_owner = some mq)
    (h_mq_owner : mq.owner_cid = cid)
    (h_ml : lookupManifest st.manifests res_id = some l)
    (h_owner : l.owner_cid = cid)
    (h_tok_pos : 0 < ptok)
    (h_tok_eq : l.tok = ptok)
    (h_sha_occ : l.file_sha = st.current_sha)
    (h_nsha : 0 < nsha)
    (h_base : obase = st.tip)
    (h_sk_own : ClockWithinSkew st.t_phys clk_owner st.delta_clk)
    (h_sk_peer : ClockWithinSkew st.t_phys clk_peer st.delta_clk)
    (h_mq_ss : clk_owner < safeStopThreshold mq.expires_ns st.delta_clk)
    (h_all_ml_ss : ∀ rid2 l2, (rid2, l2) ∈ st.manifests → l2.owner_cid = cid →
      clk_owner < safeStopThreshold l2.expires_ns st.delta_clk)
    (h_pnt : st.parent ≠ .tainted_recovery)
    (h_pnd : st.parent ≠ .exclusive_drain)
    (h_ndir : st.parent_direct_taint = false)
    (h_nct : NoChildTaintedOrPending st.children) :
    (clk_peer < mq.expires_ns ∧
      (∀ rid2 l2, (rid2, l2) ∈ st.manifests → l2.owner_cid = cid → clk_peer < l2.expires_ns) ∧
      ∀ st_r, ProductStep st st_r →
        ∀ r ∈ st_r.retired_leases, r ∉ st.retired_leases → r.owner_cid = cid → r.voluntary = true) ∧
    (∃ st' : ProductState,
      ProductStep st st' ∧
      ProductSafeInv st' ∧
      st'.tip = st.tip + 1 ∧
      ∀ c ∈ st'.commits, CoupledCommitValid st'.delta_clk st'.tip st'.global_fence c) := by
  have hstep := ProductStep.coupled_merge_commit st mq res_id l cid ptok obase nsha clk_owner
    h_mq h_mq_owner h_ml h_owner h_tok_pos h_tok_eq h_sha_occ h_nsha h_base h_sk_own h_mq_ss h_all_ml_ss h_pnt h_pnd h_ndir h_nct
  have hres := product_step_preserves_inv_and_mono h_inv hstep
  rcases h_sk_own with ⟨ho1, ho2⟩
  rcases h_sk_peer with ⟨hp1, hp2⟩
  have hpeer_mq : clk_peer < mq.expires_ns := by
    unfold safeStopThreshold at h_mq_ss; omega
  have hpeer_ml : ∀ rid2 l2, (rid2, l2) ∈ st.manifests → l2.owner_cid = cid → clk_peer < l2.expires_ns := by
    intro rid2 l2 hm2 hown2
    have hss2 := h_all_ml_ss rid2 l2 hm2 hown2
    unfold safeStopThreshold at hss2; omega
  refine ⟨⟨hpeer_mq, hpeer_ml, ?_⟩, ⟨_, hstep, hres.1, by dsimp; omega, hres.1.2.2.2.2.2.1⟩⟩
  intro st_r hs_r r hr_in hr_not hr_own
  cases hs_r with
  | release_manifest _ _ _ _ _ _ _ _ =>
    dsimp at hr_in
    rcases List.mem_cons.mp hr_in with rfl | hold
    · rfl
    · exact False.elim (hr_not hold)
  | reap_expired_manifest rid2 l2 cp h_some2 h_sk2 h_exp2 =>
    dsimp at hr_in
    rcases List.mem_cons.mp hr_in with rfl | hold
    · have hss2 := h_all_ml_ss rid2 l2 (lookupManifest_some_mem h_some2) hr_own
      unfold safeStopThreshold at hss2
      rcases h_sk2 with ⟨h2a, h2b⟩; omega
    · exact False.elim (hr_not hold)
  | advance_phys_clock _ => exact False.elim (hr_not hr_in)
  | tick_global_fence => exact False.elim (hr_not hr_in)
  | claim_manifest _ _ _ _ _ _ _ => exact False.elim (hr_not hr_in)
  | acquire_merge_queue _ _ _ _ _ _ => exact False.elim (hr_not hr_in)
  | release_merge_queue _ _ _ _ => exact False.elim (hr_not hr_in)
  | reap_expired_merge_queue _ _ _ _ _ => exact False.elim (hr_not hr_in)
  | coupled_merge_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim (hr_not hr_in)
  | claim_child _ _ _ _ _ _ _ _ => exact False.elim (hr_not hr_in)
  | release_child _ _ _ _ => exact False.elim (hr_not hr_in)
  | release_child_dirty_stage_pending _ _ _ _ => exact False.elim (hr_not hr_in)
  | release_shared_parent _ _ _ => exact False.elim (hr_not hr_in)
  | reap_child_stage_pending _ _ _ _ _ _ _ => exact False.elim (hr_not hr_in)
  | reconcile_cas_conflict _ _ _ _ _ => exact False.elim (hr_not hr_in)
  | reconcile_pending_child _ _ _ _ => exact False.elim (hr_not hr_in)
  | recover_tainted_child _ _ _ => exact False.elim (hr_not hr_in)
  | clear_parent_taint _ _ _ => exact False.elim (hr_not hr_in)
  | admit_exclusive_drain _ _ _ _ => exact False.elim (hr_not hr_in)
  | release_exclusive_drain _ _ _ => exact False.elim (hr_not hr_in)
  | release_exclusive_drain_tainted _ _ _ => exact False.elim (hr_not hr_in)

/--
Theorem 13c (Cross-Subsystem Taint Barrier & Multi-Resource Global-Fence Permanence):
1. Whenever any child is tainted or pending-taint, or the parent is tainted, every coupled
   `ProductStep` blocks BOTH `exclusive_drain` admission AND merge-queue `tip` advancement.
2. Across any multi-step trace `ProductStar st0 st1`, shared `global_fence` and `t_phys`
   advance monotonically, and for every active manifest `(rid, l)`, every retired lease for
   resource `rid` has a strictly smaller fencing token (`r.tok < l.tok`).
-/
theorem thm13c_cross_subsystem_taint_blocks_merge_and_drain
    {st0 st1 : ProductState}
    (h_inv0 : ProductSafeInv st0)
    (h_star : ProductStar st0 st1) :
    st0.global_fence ≤ st1.global_fence ∧
    st0.t_phys ≤ st1.t_phys ∧
    (∀ rid l, (rid, l) ∈ st1.manifests → ∀ r ∈ st1.retired_leases, r.res_id = rid → r.tok < l.tok ∧ r.tok ≠ l.tok) ∧
    ((HasTaintedOrPending st1.children ∨ st1.parent = .tainted_recovery ∨ st1.parent_direct_taint = true) →
      (∀ st', ProductStep st1 st' → st'.parent ≠ .exclusive_drain) ∧
      (∀ st', ProductStep st1 st' → st'.tip = st1.tip)) := by
  have hmono : ProductSafeInv st1 ∧ st0.global_fence ≤ st1.global_fence ∧ st0.t_phys ≤ st1.t_phys := by
    induction h_star with
    | refl _ => exact ⟨h_inv0, Nat.le_refl _, Nat.le_refl _⟩
    | step hs _ ih =>
      have h1 := product_step_preserves_inv_and_mono h_inv0 hs
      have h2 := ih h1.1
      exact ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩
  refine ⟨hmono.2.1, hmono.2.2, ?_, ?_⟩
  · intro rid l hm r hr hreq
    have hlt := (hmono.1.2.2.1 (rid, l) hm).2.2.2.2 r hr hreq
    exact ⟨hlt, Nat.ne_of_lt hlt⟩
  · intro h_fault
    have h_tr_iff := hmono.1.2.2.2.2.2.2.2.2.1
    have h_tp_nd := hmono.1.2.2.2.2.2.2.2.2.2.2.2.1
    have h_parent_nd : st1.parent ≠ .exclusive_drain := by
      rcases h_fault with htp | htr | hdt
      · exact h_tp_nd htp
      · rw [htr]; decide
      · have htr := h_tr_iff.mpr hdt; rw [htr]; decide
    constructor
    · intro st' hs
      cases hs with
      | coupled_merge_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_pnt _ h_ndir h_nct =>
        rcases h_fault with htp | htr | hdt
        · exact False.elim (h_nct htp)
        · exact False.elim (h_pnt htr)
        · rw [h_ndir] at hdt; cases hdt
      | claim_child _ _ _ _ _ _ _ _ => dsimp; decide
      | release_shared_parent _ _ _ => dsimp; decide
      | reconcile_pending_child _ _ _ _ => dsimp; decide
      | clear_parent_taint _ _ _ => dsimp; decide
      | release_exclusive_drain _ _ _ => dsimp; decide
      | release_exclusive_drain_tainted _ _ _ => dsimp; decide
      | admit_exclusive_drain _ h_nt h_all_clean h_ndir =>
        rcases h_fault with htp | htr | hdt
        · rcases htp with ht | ⟨rem, hp⟩
          · have hc := h_all_clean _ ht; cases hc
          · have hc := h_all_clean _ hp; cases hc
        · exact False.elim (h_nt htr)
        · rw [h_ndir] at hdt; cases hdt
      | _ => exact h_parent_nd
    · intro st' hs
      cases hs with
      | coupled_merge_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_pnt _ h_ndir h_nct =>
        rcases h_fault with htp | htr | hdt
        · exact False.elim (h_nct htp)
        · exact False.elim (h_pnt htr)
        · rw [h_ndir] at hdt; cases hdt
      | _ => rfl

/--
Theorem 13d (Coupled Boundary Counterexamples & Load-Bearing Guard Necessity):
1. **Clock-Skew TCB Boundary (`+1 ns`)**: If a peer drifts past `delta_clk` by even `1 ns`,
   an owner strictly inside `safeStopThreshold` can overlap with peer expiry (`expires_ns <= clk_peer`).
2. **Uncoupled Merge Counterexample**: Dropping only `NoChildTaintedOrPending` admits a merge commit
   while a child is `.pending_taint 2`, advancing `tip` and immediately breaking `ProductSafeInv`.
3. **Transition-Level Guard Necessity**: Over `ProductStep`, expired `merge_queue_owner` safe-stop
   windows, expired manifest safe-stop windows, zero tokens, or child taints strictly block tip
   advancement, and any commit advancing `commits` enforces `0 < manifest_tok`, `0 < current_sha`,
   `commit_base_tip = st.tip`, and `new_tip = st.tip + 1`.
-/
theorem thm13d_uncoupled_and_skew_violation_cex
    (acq_A ttl_ns delta_clk : Nat)
    (h_ttl_skew : 2 * delta_clk < ttl_ns)
    (st st' : ProductState) (hs : ProductStep st st') :
    (let expires_ns := acq_A + ttl_ns
     ∃ t_phys clk_owner clk_peer : Nat,
       ClockWithinSkew t_phys clk_owner delta_clk ∧
       clk_peer = t_phys + delta_clk + 1 ∧
       clk_owner < safeStopThreshold expires_ns delta_clk ∧
       expires_ns ≤ clk_peer) ∧
    (∃ su su' : ProductState,
       ProductSafeInv su ∧
       su.parent = .shared_parent ∧
       su.parent_direct_taint = false ∧
       HasTaintedOrPending su.children ∧
       UncoupledMergeCommitStep su su' ∧
       su'.tip = su.tip + 1 ∧
       ¬ ProductSafeInv su') ∧
    ((∀ mq, st.merge_queue_owner = some mq →
        safeStopThreshold mq.expires_ns st.delta_clk + st.delta_clk ≤ st.t_phys →
        st'.tip = st.tip) ∧
     (HasTaintedOrPending st.children → st'.tip = st.tip) ∧
     (∀ c, st'.commits = c :: st.commits →
        0 < c.manifest_tok_at_commit ∧
        0 < st'.current_sha ∧
        c.commit_base_tip = st.tip ∧
        c.new_tip = st.tip + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let expires_ns := acq_A + ttl_ns
    let clk_owner := expires_ns - 2 * delta_clk - 1
    let t_phys := clk_owner + delta_clk
    let clk_peer := t_phys + delta_clk + 1
    refine ⟨t_phys, clk_owner, clk_peer, ?_, rfl, ?_, ?_⟩
    · unfold ClockWithinSkew; dsimp [t_phys, clk_owner, expires_ns]; omega
    · unfold safeStopThreshold; dsimp [clk_owner, expires_ns]; omega
    · dsimp [clk_peer, t_phys, clk_owner, expires_ns]; omega
  · let l0 : ActiveManifestLease := {
      owner_cid := 1, tok := 2, acquired_ns := 10_000, expires_ns := 20_000, file_sha := 777
    }
    let mq0 : MergeQueueLease := {
      owner_cid := 1, fencing_token := 3, acquired_ns := 10_000, expires_ns := 20_000
    }
    let su : ProductState := {
      delta_clk := 500, r_cas := 2, t_phys := 10_500, global_fence := 3, current_sha := 777,
      manifests := [(0, l0)], retired_leases := [], merge_queue_owner := some mq0,
      tip := 10, commits := [], parent := .shared_parent, parent_direct_taint := false,
      children := [.pending_taint 2, .clean_free]
    }
    have h_inv_u : ProductSafeInv su := by
      refine ⟨by decide, ⟨(fun _ h => by cases h), trivial⟩, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; simp [su] at hp; subst hp
        exact ⟨by decide, by decide, by decide, by decide, fun _ h => by cases h⟩
      · intro _ h; dsimp [su] at h; cases h
      · intro mq hq; dsimp [su] at hq; injection hq with heq; subst heq
        exact ⟨by decide, by decide, by decide⟩
      · intro _ h; dsimp [su] at h; cases h
      · intro h; dsimp [su] at h; cases h
      · constructor <;> (intro h; dsimp [su] at h; cases h)
      · intro rem hm; simp [su] at hm; dsimp [su]; omega
      · intro exp hm; simp [su] at hm
      · intro _; decide
      · intro _; decide
      · intro h; dsimp [su] at h; cases h
    have h_all_ss_u : ∀ rid2 l2, (rid2, l2) ∈ su.manifests → l2.owner_cid = 1 →
        10_000 < safeStopThreshold l2.expires_ns su.delta_clk := by
      intro rid2 l2 hm _; simp [su] at hm; rcases hm with ⟨_, rfl⟩
      unfold safeStopThreshold; dsimp [su, l0]; omega
    have h_ustep := UncoupledMergeCommitStep.commit_dropping_only_child_taint su mq0 0 l0 1 2 10 888 10_000
      rfl rfl rfl rfl (by decide) rfl rfl (by decide) rfl
      ⟨by dsimp [su]; omega, by dsimp [su]; omega⟩
      (by unfold safeStopThreshold; dsimp [su, mq0]; omega)
      h_all_ss_u
      (by decide) (by decide) rfl
    refine ⟨su, _, h_inv_u, rfl, rfl, Or.inr ⟨2, by simp [su]⟩, h_ustep, rfl, ?_⟩
    intro h_inv'
    have h_c_valid := h_inv'.2.2.2.2.2.1 _ List.mem_cons_self
    exact h_c_valid.2.2.2.2.2.2.2.2.2.2.2.2.2 (Or.inr ⟨2, by simp [su]⟩)
  · intro mq hmq htime
    cases hs with
    | coupled_merge_commit mq2 _ _ _ _ _ _ _ h_mq2 _ _ _ _ _ _ _ _ h_sk h_mq_ss _ _ _ _ _ =>
      rw [hmq] at h_mq2; injection h_mq2 with heq; subst heq
      rcases h_sk with ⟨hsk1, _⟩; omega
    | _ => rfl
  · intro htp
    cases hs with
    | coupled_merge_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_nct =>
      exact False.elim (h_nct htp)
    | _ => rfl
  · intro c hcm
    cases hs with
    | coupled_merge_commit _ _ _ _ ptok obase nsha _ _ _ _ _ h_tp _ _ h_nsha h_base _ _ _ _ _ _ _ =>
      dsimp at hcm; injection hcm with hc_eq _; subst hc_eq
      exact ⟨h_tp, h_nsha, h_base, by dsimp; omega⟩
    | advance_phys_clock _ => have hlen := congrArg List.length hcm; simp at hlen
    | tick_global_fence => have hlen := congrArg List.length hcm; simp at hlen
    | claim_manifest _ _ _ _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | release_manifest _ _ _ _ _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | reap_expired_manifest _ _ _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | acquire_merge_queue _ _ _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | release_merge_queue _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | reap_expired_merge_queue _ _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | claim_child _ _ _ _ _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | release_child _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | release_child_dirty_stage_pending _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | release_shared_parent _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | reap_child_stage_pending _ _ _ _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | reconcile_cas_conflict _ _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | reconcile_pending_child _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | recover_tainted_child _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | clear_parent_taint _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | admit_exclusive_drain _ _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | release_exclusive_drain _ _ _ => have hlen := congrArg List.length hcm; simp at hlen
    | release_exclusive_drain_tainted _ _ _ => have hlen := congrArg List.length hcm; simp at hlen

/-! ### 14-Step Write-Ahead NATS KV Simulation into the Coupled Product Automaton -/

/-- Fail-closed parent-mode projection matching `absMultiKey` across single-key write-ahead NATS states. -/
def absWriteAheadParent (ns : MultiKeyNatsState) : ParentMode :=
  if !ns.pending_taints.isEmpty || !ns.tainted_children.isEmpty then
    .tainted_recovery
  else
    match ns.parent_state with
    | .cleanFree => .clean_free
    | .held => .shared_parent
    | .exclusiveDrain => .exclusive_drain
    | .taintedRecovery => .tainted_recovery

/-- Fail-closed summary child-slot projection preserving taint, held-child, and clean barriers. -/
def absWriteAheadChild (delta_clk : Nat) (ns : MultiKeyNatsState) : ChildMode :=
  if !ns.pending_taints.isEmpty || !ns.tainted_children.isEmpty then
    .tainted_recovery
  else if !ns.holders.isEmpty then
    if ns.parent_state = .taintedRecovery then .tainted_recovery else .held (2 * delta_clk + 1)
  else
    .clean_free

/-- Explicit abstraction map embedding `MultiKeyNatsState` into the slot-forest / parent-taint projection of `ProductState`. -/
def absWriteAheadToProduct (delta_clk r_cas : Nat) (ns : MultiKeyNatsState) : ProductState :=
  let p := absWriteAheadParent ns
  { delta_clk := delta_clk
    r_cas := r_cas
    t_phys := 0
    global_fence := ns.fencing_token
    current_sha := 1
    manifests := []
    retired_leases := []
    merge_queue_owner := none
    tip := 0
    commits := []
    parent := p
    parent_direct_taint := decide (p = .tainted_recovery)
    children := [absWriteAheadChild delta_clk ns] }

private theorem absWriteAheadToProduct_safe (delta_clk r_cas : Nat) (ns : MultiKeyNatsState)
    (h_inv : WriteAheadInv ns) :
    ProductSafeInv (absWriteAheadToProduct delta_clk r_cas ns) := by
  rcases h_inv with ⟨h_dr, h_cf, _⟩
  refine ⟨by dsimp [absWriteAheadToProduct]; decide, trivial, (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), (fun _ h => by cases h), trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h_ed
    dsimp [absWriteAheadToProduct, absWriteAheadParent] at h_ed
    cases hp : ns.pending_taints.isEmpty <;> cases htc : ns.tainted_children.isEmpty <;> simp [hp, htc] at h_ed
    cases hps : ns.parent_state <;> simp [hps] at h_ed
    have h_zero := h_dr hps
    refine ⟨?_, ?_⟩
    · intro c hc
      dsimp [absWriteAheadToProduct, absWriteAheadChild] at hc
      simp [h_zero.1, h_zero.2.1, h_zero.2.2] at hc
      exact hc
    · dsimp [absWriteAheadToProduct, absWriteAheadParent]
      simp [h_zero.2.1, h_zero.2.2, hps]
  · dsimp [absWriteAheadToProduct]
    simp
  · intro rem hm
    dsimp [absWriteAheadToProduct, absWriteAheadChild] at hm
    cases hp : ns.pending_taints.isEmpty <;> cases htc : ns.tainted_children.isEmpty <;>
      cases hh : ns.holders.isEmpty <;> cases hps : ns.parent_state <;> simp [hp, htc, hh, hps] at hm
  · intro exp hm
    dsimp [absWriteAheadToProduct, absWriteAheadChild] at hm
    cases hp : ns.pending_taints.isEmpty <;> cases htc : ns.tainted_children.isEmpty <;>
      cases hh : ns.holders.isEmpty <;> cases hps : ns.parent_state <;> simp [hp, htc, hh, hps] at hm <;>
      (subst hm; dsimp [absWriteAheadToProduct]; omega)
  · intro htp
    dsimp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild] at htp ⊢
    cases hp : ns.pending_taints.isEmpty <;> cases htc : ns.tainted_children.isEmpty <;>
      cases hh : ns.holders.isEmpty <;> cases hps : ns.parent_state <;> simp [hp, htc, hh, hps] at htp ⊢ <;>
      (rcases htp with ht | ⟨_, hpt⟩ <;> simp at *)
  · intro hh_ex
    dsimp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild] at hh_ex ⊢
    rcases hh_ex with ⟨exp, hm⟩
    cases hp : ns.pending_taints.isEmpty <;> cases htc : ns.tainted_children.isEmpty <;>
      cases hh : ns.holders.isEmpty <;> cases hps : ns.parent_state <;> simp [hp, htc, hh, hps] at hm ⊢
    have h_h_nil := (h_dr hps).1
    rw [h_h_nil] at hh; simp at hh
  · intro h_cfree
    dsimp [absWriteAheadToProduct, absWriteAheadParent] at h_cfree
    cases hp : ns.pending_taints.isEmpty <;> cases htc : ns.tainted_children.isEmpty <;> simp [hp, htc] at h_cfree
    cases hps : ns.parent_state <;> simp [hps] at h_cfree
    have h_zero := h_cf hps
    refine ⟨?_, ?_⟩
    · intro c hc
      dsimp [absWriteAheadToProduct, absWriteAheadChild] at hc
      simp [h_zero.1, h_zero.2.1, h_zero.2.2] at hc
      exact hc
    · dsimp [absWriteAheadToProduct, absWriteAheadParent]
      simp [h_zero.2.1, h_zero.2.2, hps]

private theorem isEmpty_false_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    xs.isEmpty = false := by
  cases xs with
  | nil => cases h
  | cons _ _ => rfl

private theorem absWriteAhead_simulates_step
    (cfg : HealthThresholds) (delta_clk r_cas : Nat)
    {ns ns' : MultiKeyNatsState} {act : WriteAheadAction}
    (h_inv : WriteAheadInv ns) (h_step : WriteAheadNatsStep cfg ns act ns') :
    ProductStar (absWriteAheadToProduct delta_clk r_cas ns) (absWriteAheadToProduct delta_clk r_cas ns') := by
  rcases h_inv with ⟨h_dr, h_cf, h_tc_dur⟩
  cases h_step with
  | reserve_parent_held h_ok =>
    unfold reserveParentAdmittedWA at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_ok
    rcases h_ok with ⟨⟨⟨hps, hh⟩, hp⟩, htc⟩
    have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .clean_free, parent_direct_taint := false,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hps, hh, hp, htc]
    have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .held, fencing_token := ns.fencing_token + 1 } =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hh, hp, htc]
    rw [h_s0, h_s1]
    have st1 := ProductStep.claim_child
      { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
        current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
        tip := 0, commits := [], parent := .clean_free, parent_direct_taint := false,
        children := [.clean_free] }
      0 0 (2 * delta_clk + 1) (Or.inl rfl) rfl rfl ⟨by dsimp; omega, by dsimp; omega⟩ (by dsimp; omega)
    have st2 := ProductStep.release_child
      { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
        current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
        tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
        children := [.held (0 + (2 * delta_clk + 1))] }
      0 (0 + (2 * delta_clk + 1)) (by dsimp; decide) rfl
    exact ProductStar.step st1 (ProductStar.step st2 (ProductStar.refl _))
  | insert_child_holder cid h_ok _ =>
    unfold childAdmittedWA at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_ok
    rcases h_ok with ⟨⟨hps, hp⟩, htc⟩
    cases hh : ns.holders.isEmpty with
    | true =>
      have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
          { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
            current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
            tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
            children := [.clean_free] } := by
        simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hps, hh, hp, htc]
      have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with holders := cid :: ns.holders, fencing_token := ns.fencing_token + 1 } =
          { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
            current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
            tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
            children := [.held (2 * delta_clk + 1)] } := by
        simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hps, hp, htc]
      rw [h_s0, h_s1]
      have st1 := ProductStep.claim_child
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
          children := [.clean_free] }
        0 0 (2 * delta_clk + 1) (Or.inr rfl) rfl rfl ⟨by dsimp; omega, by dsimp; omega⟩ (by dsimp; omega)
      simp only [setAt, Nat.zero_add] at st1
      exact ProductStar.step st1 (ProductStar.refl _)
    | false =>
      have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with holders := cid :: ns.holders, fencing_token := ns.fencing_token + 1 } =
          { absWriteAheadToProduct delta_clk r_cas ns with global_fence := (absWriteAheadToProduct delta_clk r_cas ns).global_fence + 1 } := by
        simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hps, hh, hp, htc]
      rw [h_eq]
      exact ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _)
  | stage_pending_taint cid _ h_in h_nd _ _ =>
    have hh_f : ns.holders.isEmpty = false := isEmpty_false_of_mem h_in
    cases hp : ns.pending_taints.isEmpty with
    | false =>
      have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with pending_taints := cid :: ns.pending_taints } =
          absWriteAheadToProduct delta_clk r_cas ns := by
        simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp]
      rw [h_eq]; exact ProductStar.refl _
    | true =>
      cases htc : ns.tainted_children.isEmpty with
      | false =>
        have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with pending_taints := cid :: ns.pending_taints } =
            absWriteAheadToProduct delta_clk r_cas ns := by
          simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc]
        rw [h_eq]; exact ProductStar.refl _
      | true =>
        cases hps : ns.parent_state with
        | cleanFree =>
          have hnil := (h_cf hps).1; rw [hnil] at h_in; cases h_in
        | exclusiveDrain => exact False.elim (h_nd hps)
        | taintedRecovery =>
          have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .taintedRecovery, pending_taints := cid :: ns.pending_taints } =
              absWriteAheadToProduct delta_clk r_cas ns := by
            simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc, hh_f, hps]
          rw [h_eq]; exact ProductStar.refl _
        | held =>
          have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
              { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
                current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
                children := [.held (2 * delta_clk + 1)] } := by
            simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc, hh_f, hps]
          have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .held, pending_taints := cid :: ns.pending_taints } =
              { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
                current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
                children := [.tainted_recovery] } := by
            simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild]
          rw [h_s0, h_s1]
          have st1 := ProductStep.release_child_dirty_stage_pending
            { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
              current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
              tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
              children := [.held (2 * delta_clk + 1)] }
            0 (2 * delta_clk + 1) (by dsimp; decide) rfl
          have st2 := ProductStep.reconcile_pending_child
            { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
              current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
              tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
              children := [.pending_taint r_cas] }
            0 r_cas (by dsimp; decide) rfl
          exact ProductStar.step st1 (ProductStar.step st2 (ProductStar.refl _))
  | commit_child_taint cid h_pend _ =>
    have hp_f : ns.pending_taints.isEmpty = false := isEmpty_false_of_mem h_pend
    have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with tainted_children := cid :: ns.tainted_children } =
        absWriteAheadToProduct delta_clk r_cas ns := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp_f]
    rw [h_eq]; exact ProductStar.refl _
  | materialize_parent_taint cid h_pend _ =>
    have hp_f : ns.pending_taints.isEmpty = false := isEmpty_false_of_mem h_pend
    have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .taintedRecovery, fencing_token := ns.fencing_token + 1 } =
        { absWriteAheadToProduct delta_clk r_cas ns with global_fence := (absWriteAheadToProduct delta_clk r_cas ns).global_fence + 1 } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp_f]
    rw [h_eq]; exact ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _)
  | delete_tainted_holder cid h_pend _ _ _ =>
    have hp_f : ns.pending_taints.isEmpty = false := isEmpty_false_of_mem h_pend
    have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with holders := ns.holders.filter (· != cid) } =
        absWriteAheadToProduct delta_clk r_cas ns := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp_f]
    rw [h_eq]; exact ProductStar.refl _
  | reconcile_clear_pending cid _ _ h_tc _ =>
    have htc_f : ns.tainted_children.isEmpty = false := isEmpty_false_of_mem h_tc
    have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with pending_taints := ns.pending_taints.filter (· != cid) } =
        absWriteAheadToProduct delta_clk r_cas ns := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, htc_f]
    rw [h_eq]; exact ProductStar.refl _
  | delete_clean_holder cid _ h_in _ h_nd _ =>
    have hh_f : ns.holders.isEmpty = false := isEmpty_false_of_mem h_in
    cases hp : ns.pending_taints.isEmpty with
    | false =>
      have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with holders := ns.holders.filter (· != cid), fencing_token := ns.fencing_token + 1 } =
          { absWriteAheadToProduct delta_clk r_cas ns with global_fence := (absWriteAheadToProduct delta_clk r_cas ns).global_fence + 1 } := by
        simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp]
      rw [h_eq]; exact ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _)
    | true =>
      cases htc : ns.tainted_children.isEmpty with
      | false =>
        have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with holders := ns.holders.filter (· != cid), fencing_token := ns.fencing_token + 1 } =
            { absWriteAheadToProduct delta_clk r_cas ns with global_fence := (absWriteAheadToProduct delta_clk r_cas ns).global_fence + 1 } := by
          simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc]
        rw [h_eq]; exact ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _)
      | true =>
        cases hrem : (ns.holders.filter (· != cid)).isEmpty with
        | false =>
          have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with holders := ns.holders.filter (· != cid), fencing_token := ns.fencing_token + 1 } =
              { absWriteAheadToProduct delta_clk r_cas ns with global_fence := (absWriteAheadToProduct delta_clk r_cas ns).global_fence + 1 } := by
            simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc, hh_f, hrem]
          rw [h_eq]; exact ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _)
        | true =>
          cases hps : ns.parent_state with
          | cleanFree =>
            have hnil := (h_cf hps).1; rw [hnil] at h_in; cases h_in
          | exclusiveDrain => exact False.elim (h_nd hps)
          | held =>
            have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
                { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
                  current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                  tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
                  children := [.held (2 * delta_clk + 1)] } := by
              simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc, hh_f, hps]
            have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .held, holders := ns.holders.filter (· != cid), fencing_token := ns.fencing_token + 1 } =
                { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
                  current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                  tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
                  children := [.clean_free] } := by
              simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc, hrem]
            rw [h_s0, h_s1]
            have st1 := ProductStep.release_child
              { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
                current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
                children := [.held (2 * delta_clk + 1)] }
              0 (2 * delta_clk + 1) (by dsimp; decide) rfl
            exact ProductStar.step st1 (ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _))
          | taintedRecovery =>
            have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
                { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
                  current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                  tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
                  children := [.tainted_recovery] } := by
              simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc, hh_f, hps]
            have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .taintedRecovery, holders := ns.holders.filter (· != cid), fencing_token := ns.fencing_token + 1 } =
                { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
                  current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                  tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
                  children := [.clean_free] } := by
              simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc, hrem]
            rw [h_s0, h_s1]
            have st1 := ProductStep.recover_tainted_child
              { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
                current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
                children := [.tainted_recovery] }
              0 (by dsimp; decide) rfl
            exact ProductStar.step st1 (ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _))
  | reconcile_reset_empty_held_parent h_held h_no_h h_no_p h_no_tc =>
    have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, h_held, h_no_h, h_no_p, h_no_tc]
    have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .cleanFree, fencing_token := ns.fencing_token + 1 } =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .clean_free, parent_direct_taint := false,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, h_no_h, h_no_p, h_no_tc]
    rw [h_s0, h_s1]
    have st1 := ProductStep.release_shared_parent
      { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
        current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
        tip := 0, commits := [], parent := .shared_parent, parent_direct_taint := false,
        children := [.clean_free] }
      rfl rfl (by intro c hc; simp at hc; exact hc)
    exact ProductStar.step st1 (ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _))
  | claim_drain h_ok =>
    unfold drainAdmittedWA at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_ok
    rcases h_ok with ⟨⟨⟨hps, hh⟩, hp⟩, htc⟩
    have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .clean_free, parent_direct_taint := false,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hps, hh, hp, htc]
    have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .exclusiveDrain, fencing_token := ns.fencing_token + 1 } =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .exclusive_drain, parent_direct_taint := false,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hh, hp, htc]
    rw [h_s0, h_s1]
    exact ProductStar.step
      (ProductStep.admit_exclusive_drain _ (by dsimp; decide) (by dsimp; decide) (by intro c hc; simp at hc; exact hc) rfl)
      (ProductStar.refl _)
  | release_drain smp h_drain_eq =>
    have h_zero := h_dr h_drain_eq
    have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .exclusive_drain, parent_direct_taint := false,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, h_drain_eq, h_zero.1, h_zero.2.1, h_zero.2.2]
    unfold evalReleaseHealth
    cases hc : isHealthSampleClean cfg smp with
    | true =>
      simp only [↓reduceIte]
      have h_s1 : absWriteAheadToProduct delta_clk r_cas
          { ns with parent_state := .cleanFree, parent_direct_taint := !true, fencing_token := ns.fencing_token + 1 } =
          { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
            current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
            tip := 0, commits := [], parent := .clean_free, parent_direct_taint := false,
            children := [.clean_free] } := by
        simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, h_zero.1, h_zero.2.1, h_zero.2.2]
      rw [h_s0, h_s1]
      have st1 := ProductStep.release_exclusive_drain
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .exclusive_drain, parent_direct_taint := false,
          children := [.clean_free] }
        rfl (by intro c hcm; simp at hcm; exact hcm) rfl
      exact ProductStar.step st1 (ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h_s1 : absWriteAheadToProduct delta_clk r_cas
          { ns with parent_state := .taintedRecovery, parent_direct_taint := !false, fencing_token := ns.fencing_token + 1 } =
          { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
            current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
            tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
            children := [.clean_free] } := by
        simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, h_zero.1, h_zero.2.1, h_zero.2.2]
      rw [h_s0, h_s1]
      exact ProductStar.step
        (ProductStep.release_exclusive_drain_tainted _ rfl (by intro c hcm; simp at hcm; exact hcm) rfl)
        (ProductStar.refl _)
  | clear_child_taint cid _ h_tc _ _ _ =>
    have htc_f : ns.tainted_children.isEmpty = false := isEmpty_false_of_mem h_tc
    have htc_ne : ns.tainted_children ≠ [] := by intro hn; rw [hn] at h_tc; cases h_tc
    cases hp : ns.pending_taints.isEmpty with
    | false =>
      have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with tainted_children := ns.tainted_children.filter (· != cid), fencing_token := ns.fencing_token + 1 } =
          { absWriteAheadToProduct delta_clk r_cas ns with global_fence := (absWriteAheadToProduct delta_clk r_cas ns).global_fence + 1 } := by
        simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp]
      rw [h_eq]; exact ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _)
    | true =>
      have hp_nil : ns.pending_taints = [] := by
        cases hpl : ns.pending_taints with
        | nil => rfl
        | cons _ _ => rw [hpl] at hp; simp at hp
      have h_par_tr : ns.parent_state = .taintedRecovery := by
        rcases h_tc_dur htc_ne with htr | hpne
        · exact htr
        · exact False.elim (hpne hp_nil)
      cases hrem : (ns.tainted_children.filter (· != cid)).isEmpty with
      | false =>
        have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with tainted_children := ns.tainted_children.filter (· != cid), fencing_token := ns.fencing_token + 1 } =
            { absWriteAheadToProduct delta_clk r_cas ns with global_fence := (absWriteAheadToProduct delta_clk r_cas ns).global_fence + 1 } := by
          simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc_f, hrem]
        rw [h_eq]; exact ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _)
      | true =>
        cases hh : ns.holders.isEmpty with
        | false =>
          have h_eq : absWriteAheadToProduct delta_clk r_cas { ns with tainted_children := ns.tainted_children.filter (· != cid), fencing_token := ns.fencing_token + 1 } =
              { absWriteAheadToProduct delta_clk r_cas ns with global_fence := (absWriteAheadToProduct delta_clk r_cas ns).global_fence + 1 } := by
            simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc_f, hrem, hh, h_par_tr]
          rw [h_eq]; exact ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _)
        | true =>
          have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
              { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
                current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
                children := [.tainted_recovery] } := by
            simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, htc_f]
          have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with tainted_children := ns.tainted_children.filter (· != cid), fencing_token := ns.fencing_token + 1 } =
              { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
                current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
                tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
                children := [.clean_free] } := by
            simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hp, hrem, hh, h_par_tr]
          rw [h_s0, h_s1]
          have st1 := ProductStep.recover_tainted_child
            { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
              current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
              tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
              children := [.tainted_recovery] }
            0 (by dsimp; decide) rfl
          exact ProductStar.step st1 (ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _))
  | auto_clean_parent_after_children h_tr _ h_no_h h_no_p h_no_tc =>
    have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, h_tr, h_no_h, h_no_p, h_no_tc]
    have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .cleanFree, fencing_token := ns.fencing_token + 1 } =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .clean_free, parent_direct_taint := false,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, h_no_h, h_no_p, h_no_tc]
    rw [h_s0, h_s1]
    have st1 := ProductStep.clear_parent_taint
      { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
        current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
        tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
        children := [.clean_free] }
      (by dsimp; decide) rfl (by intro c hc; simp at hc; exact hc)
    exact ProductStar.step st1 (ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _))
  | clear_parent_taint_strict _ h_ok =>
    unfold clearParentAdmittedStrict at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_ok
    rcases h_ok with ⟨⟨⟨⟨h_tr, hh⟩, hp⟩, htc⟩, _⟩
    have h_s0 : absWriteAheadToProduct delta_clk r_cas ns =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, h_tr, hh, hp, htc]
    have h_s1 : absWriteAheadToProduct delta_clk r_cas { ns with parent_state := .cleanFree, parent_direct_taint := false, fencing_token := ns.fencing_token + 1 } =
        { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token + 1,
          current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
          tip := 0, commits := [], parent := .clean_free, parent_direct_taint := false,
          children := [.clean_free] } := by
      simp [absWriteAheadToProduct, absWriteAheadParent, absWriteAheadChild, hh, hp, htc]
    rw [h_s0, h_s1]
    have st1 := ProductStep.clear_parent_taint
      { delta_clk := delta_clk, r_cas := r_cas, t_phys := 0, global_fence := ns.fencing_token,
        current_sha := 1, manifests := [], retired_leases := [], merge_queue_owner := none,
        tip := 0, commits := [], parent := .tainted_recovery, parent_direct_taint := true,
        children := [.clean_free] }
      (by dsimp; decide) rfl (by intro c hc; simp at hc; exact hc)
    exact ProductStar.step st1 (ProductStar.step (ProductStep.tick_global_fence _) (ProductStar.refl _))

/--
Theorem 13e (14-Step Single-Key Write-Ahead NATS Simulation into Coupled Product Automaton):
Under the explicit abstraction map `absWriteAheadToProduct delta_clk r_cas`:
1. Every `MultiKeyNatsState` satisfying `WriteAheadInv` projects to a `ProductSafeInv` state.
2. Every single-key step `WriteAheadNatsStep cfg ns act ns'` from a `WriteAheadInv ns` state
   either stutters or simulates a valid `ProductStar` transition preserving `ProductSafeInv`.
3. Whenever any child taint is pending or active (`pending_taints ≠ [] ∨ tainted_children ≠ []`)
   or the parent is `.taintedRecovery`, every coupled `ProductStep` from the projected state
   blocks both `exclusive_drain` admission and merge-queue `tip` advancement.
-/
theorem thm13e_writeahead_nats_refines_coupled_product
    (cfg : HealthThresholds) (delta_clk r_cas : Nat)
    (ns ns' : MultiKeyNatsState) (act : WriteAheadAction)
    (h_inv : WriteAheadInv ns) :
    ProductSafeInv (absWriteAheadToProduct delta_clk r_cas ns) ∧
    (WriteAheadNatsStep cfg ns act ns' →
      ProductStar (absWriteAheadToProduct delta_clk r_cas ns) (absWriteAheadToProduct delta_clk r_cas ns') ∧
      ProductSafeInv (absWriteAheadToProduct delta_clk r_cas ns')) ∧
    ((ns.pending_taints ≠ [] ∨ ns.tainted_children ≠ [] ∨ ns.parent_state = .taintedRecovery) →
      ∀ st', ProductStep (absWriteAheadToProduct delta_clk r_cas ns) st' →
        st'.parent ≠ .exclusive_drain ∧ st'.tip = (absWriteAheadToProduct delta_clk r_cas ns).tip) := by
  have h_safe := absWriteAheadToProduct_safe delta_clk r_cas ns h_inv
  refine ⟨h_safe, ?_, ?_⟩
  · intro h_step
    have h_star := absWriteAhead_simulates_step cfg delta_clk r_cas h_inv h_step
    exact ⟨h_star, thm13a_coupled_four_subsystem_safety_invariance h_safe h_star⟩
  · intro h_fault st' h_pstep
    have h_abs_tr : (absWriteAheadToProduct delta_clk r_cas ns).parent = .tainted_recovery := by
      dsimp [absWriteAheadToProduct, absWriteAheadParent]
      rcases h_fault with hp | htc | hpar
      · have hpf : ns.pending_taints.isEmpty = false := by
          cases h : ns.pending_taints with
          | nil => exact absurd h hp
          | cons _ _ => rfl
        simp [hpf]
      · have htcf : ns.tainted_children.isEmpty = false := by
          cases h : ns.tainted_children with
          | nil => exact absurd h htc
          | cons _ _ => rfl
        simp [htcf]
      · cases ns.pending_taints.isEmpty <;> cases ns.tainted_children.isEmpty <;> simp [hpar]
    have h13c := (thm13c_cross_subsystem_taint_blocks_merge_and_drain h_safe (ProductStar.refl _)).2.2.2
      (Or.inr (Or.inl h_abs_tr))
    exact ⟨h13c.1 st' h_pstep, h13c.2 st' h_pstep⟩

end ConvMeshSpec
