/-
ConvMeshSpec/TraceMonitor.lean
==============================
Module 7 of 8 (Zero-Mathlib Lean 4 v4.30.0): Verified executable trace-conformance
monitor for the coupled 4-subsystem product automaton (`CoupledProductAutomaton`).
Provides pure, total, computable validators `checkProductInv`, `execProductAction`,
`checkProductStep`, and `checkProductTrace` together with exact soundness and
completeness (`thm14_trace_monitor_sound_and_complete`).
-/

import ConvMeshSpec.CoupledProductAutomaton

namespace ConvMeshSpec

/-- Computable check matching `ClockWithinSkew t_phys clk delta_clk`. -/
def checkClockWithinSkew (t_phys clk delta_clk : Nat) : Bool :=
  decide (t_phys ≤ clk + delta_clk) && decide (clk ≤ t_phys + delta_clk)

/-- Computable check matching `AllClean xs`. -/
def checkAllClean (xs : List ChildMode) : Bool :=
  xs.all (fun c => decide (c = ChildMode.clean_free))

/-- Computable check matching `NoChildTaintedOrPending xs`. -/
def checkNoChildTaintedOrPending (xs : List ChildMode) : Bool :=
  xs.all (fun c =>
    match c with
    | .tainted_recovery => false
    | .pending_taint _ => false
    | _ => true)

/-- Computable check matching `¬ HasHeld xs`. -/
def checkNoHeld (xs : List ChildMode) : Bool :=
  xs.all (fun c =>
    match c with
    | .held _ => false
    | _ => true)

/-- Computable check matching `ChildrenCasBounded r_cas xs`. -/
def checkChildrenCasBounded (r_cas : Nat) (xs : List ChildMode) : Bool :=
  xs.all (fun c =>
    match c with
    | .pending_taint rem => decide (rem ≤ r_cas)
    | _ => true)

/-- Computable check matching `HeldChildrenSkewSafe delta_clk xs`. -/
def checkHeldChildrenSkewSafe (delta_clk : Nat) (xs : List ChildMode) : Bool :=
  xs.all (fun c =>
    match c with
    | .held exp => decide (2 * delta_clk < exp)
    | _ => true)

/-- Computable check matching `CommitsChainStrict cur_tip cs`. -/
def checkCommitsChainStrict : Nat → List CoupledMergeCommit → Bool
  | _, [] => true
  | cur_tip, c :: rest =>
      decide (c.new_tip = cur_tip) &&
      decide (c.commit_base_tip + 1 = cur_tip) &&
      checkCommitsChainStrict c.commit_base_tip rest

/-- Computable check matching `CoupledCommitValid delta_clk tip_now global_fence_now c`. -/
def checkCoupledCommitValid (delta_clk tip_now global_fence_now : Nat) (c : CoupledMergeCommit) : Bool :=
  decide (0 < c.queue_fence_at_commit) &&
  decide (c.queue_fence_at_commit ≤ global_fence_now) &&
  decide (0 < c.manifest_tok_at_commit) &&
  decide (c.manifest_tok_at_commit ≤ global_fence_now) &&
  decide (c.manifest_owner_at_commit = c.committer_cid) &&
  decide (c.manifest_sha_at_commit = c.observed_sha_at_commit) &&
  decide (c.new_tip = c.commit_base_tip + 1) &&
  decide (c.new_tip ≤ tip_now) &&
  decide (c.t_phys_at_commit + delta_clk < c.manifest_exp_at_commit) &&
  decide (c.t_phys_at_commit + delta_clk < c.queue_exp_at_commit) &&
  decide (c.parent_at_commit ≠ .tainted_recovery) &&
  decide (c.parent_at_commit ≠ .exclusive_drain) &&
  decide (c.parent_direct_taint_at_commit = false) &&
  checkNoChildTaintedOrPending c.children_at_commit

/-- Computable validator deciding `ProductSafeInv st` across all four coupled subsystems. -/
def checkProductInv (st : ProductState) : Bool :=
  decide (0 < st.current_sha) &&
  manifestIdsDistinctBool st.manifests &&
  st.manifests.all (fun p =>
    decide (0 < p.2.tok) &&
    decide (p.2.tok ≤ st.global_fence) &&
    decide (0 < p.2.file_sha) &&
    decide (2 * st.delta_clk < p.2.expires_ns - p.2.acquired_ns) &&
    st.retired_leases.all (fun r => !decide (r.res_id = p.1) || decide (r.tok < p.2.tok))) &&
  st.retired_leases.all (fun r =>
    decide (0 < r.tok) &&
    decide (r.tok ≤ st.global_fence) &&
    (r.voluntary || decide (r.expires_ns ≤ st.t_phys + st.delta_clk))) &&
  (match st.merge_queue_owner with
   | none => true
   | some mq =>
       decide (0 < mq.fencing_token) &&
       decide (mq.fencing_token ≤ st.global_fence) &&
       decide (2 * st.delta_clk < mq.expires_ns - mq.acquired_ns)) &&
  st.commits.all (checkCoupledCommitValid st.delta_clk st.tip st.global_fence) &&
  checkCommitsChainStrict st.tip st.commits &&
  (!decide (st.parent = .exclusive_drain) || (checkAllClean st.children && decide (st.parent_direct_taint = false))) &&
  (decide (st.parent = .tainted_recovery) == st.parent_direct_taint) &&
  checkChildrenCasBounded st.r_cas st.children &&
  checkHeldChildrenSkewSafe st.delta_clk st.children &&
  (checkNoChildTaintedOrPending st.children || decide (st.parent ≠ .exclusive_drain)) &&
  (checkNoHeld st.children || decide (st.parent ≠ .exclusive_drain)) &&
  (!decide (st.parent = .clean_free) || (checkAllClean st.children && decide (st.parent_direct_taint = false)))

/-- Explicit labeled actions for executable conformance checking of `ProductStep`. -/
inductive ProductAction where
  | advancePhysClock (dt : Nat)
  | tickGlobalFence
  | claimManifest (res_id cid clk_owner ttl_ns : Nat)
  | releaseManifest (res_id cid ptok : Nat)
  | reapExpiredManifest (res_id clk_peer : Nat)
  | acquireMergeQueue (cid clk_owner ttl_ns : Nat)
  | releaseMergeQueue (cid : Nat)
  | reapExpiredMergeQueue (clk_peer : Nat)
  | coupledMergeCommit (res_id cid presented_tok observed_base new_sha clk_owner : Nat)
  | claimChild (idx clk_owner ttl_ns : Nat)
  | releaseChild (idx : Nat) (smp : HealthSample)
  | releaseChildDirtyStagePending (idx : Nat) (smp : HealthSample)
  | releaseSharedParent
  | reapChildStagePending (idx clk_peer : Nat)
  | reconcileCasConflict (idx : Nat)
  | reconcilePendingChild (idx : Nat)
  | recoverTaintedChild (idx : Nat) (smp : HealthSample)
  | clearParentTaint (smp : HealthSample)
  | admitExclusiveDrain
  | releaseExclusiveDrain (smp : HealthSample)
  | releaseExclusiveDrainTainted (smp : HealthSample)
  deriving DecidableEq, Repr

/-- Deterministic total transition interpreter computing the unique verified post-state if all guards hold. -/
def execProductAction (cfg : HealthThresholds) (st : ProductState) (a : ProductAction) : Option ProductState :=
  match a with
  | .advancePhysClock dt =>
      some { st with t_phys := st.t_phys + dt }
  | .tickGlobalFence =>
      some { st with global_fence := st.global_fence + 1 }
  | .claimManifest res_id cid clk_owner ttl_ns =>
      match lookupManifest st.manifests res_id with
      | none =>
          if checkClockWithinSkew st.t_phys clk_owner st.delta_clk && decide (2 * st.delta_clk < ttl_ns) then
            some {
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
          else none
      | some _ => none
  | .releaseManifest res_id cid ptok =>
      match lookupManifest st.manifests res_id with
      | some l =>
          if decide (l.owner_cid = cid) && decide (0 < ptok) && decide (l.tok = ptok) then
            some {
              st with
              manifests := removeManifest st.manifests res_id
              retired_leases := { res_id := res_id, owner_cid := l.owner_cid, tok := l.tok, expires_ns := l.expires_ns, voluntary := true } :: st.retired_leases
            }
          else none
      | none => none
  | .reapExpiredManifest res_id clk_peer =>
      match lookupManifest st.manifests res_id with
      | some l =>
          if checkClockWithinSkew st.t_phys clk_peer st.delta_clk && decide (l.expires_ns ≤ clk_peer) then
            some {
              st with
              manifests := removeManifest st.manifests res_id
              retired_leases := { res_id := res_id, owner_cid := l.owner_cid, tok := l.tok, expires_ns := l.expires_ns, voluntary := false } :: st.retired_leases
            }
          else none
      | none => none
  | .acquireMergeQueue cid clk_owner ttl_ns =>
      match st.merge_queue_owner with
      | none =>
          if checkClockWithinSkew st.t_phys clk_owner st.delta_clk && decide (2 * st.delta_clk < ttl_ns) then
            some {
              st with
              global_fence := st.global_fence + 1
              merge_queue_owner := some {
                owner_cid := cid
                fencing_token := st.global_fence + 1
                acquired_ns := clk_owner
                expires_ns := clk_owner + ttl_ns
              }
            }
          else none
      | some _ => none
  | .releaseMergeQueue cid =>
      match st.merge_queue_owner with
      | some mq =>
          if decide (mq.owner_cid = cid) then
            some { st with merge_queue_owner := none }
          else none
      | none => none
  | .reapExpiredMergeQueue clk_peer =>
      match st.merge_queue_owner with
      | some mq =>
          if checkClockWithinSkew st.t_phys clk_peer st.delta_clk && decide (mq.expires_ns ≤ clk_peer) then
            some { st with merge_queue_owner := none }
          else none
      | none => none
  | .coupledMergeCommit res_id cid ptok obase nsha clk_owner =>
      match st.merge_queue_owner, lookupManifest st.manifests res_id with
      | some mq, some l =>
          if decide (mq.owner_cid = cid) &&
             decide (l.owner_cid = cid) &&
             decide (0 < ptok) &&
             decide (l.tok = ptok) &&
             decide (l.file_sha = st.current_sha) &&
             decide (0 < nsha) &&
             decide (obase = st.tip) &&
             checkClockWithinSkew st.t_phys clk_owner st.delta_clk &&
             decide (clk_owner < safeStopThreshold mq.expires_ns st.delta_clk) &&
             allOwnerLeasesSafeStop st.manifests cid clk_owner st.delta_clk &&
             decide (st.parent ≠ .tainted_recovery) &&
             decide (st.parent ≠ .exclusive_drain) &&
             decide (st.parent_direct_taint = false) &&
             checkNoChildTaintedOrPending st.children then
            some {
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
          else none
      | _, _ => none
  | .claimChild idx clk_owner ttl_ns =>
      match st.children[idx]? with
      | some .clean_free =>
          if (decide (st.parent = .clean_free) || decide (st.parent = .shared_parent)) &&
             decide (st.parent_direct_taint = false) &&
             checkClockWithinSkew st.t_phys clk_owner st.delta_clk &&
             decide (2 * st.delta_clk < ttl_ns) then
            some {
              st with
              global_fence := st.global_fence + 1
              parent := .shared_parent
              children := setAt st.children idx (.held (clk_owner + ttl_ns))
            }
          else none
      | _ => none
  | .releaseChild idx smp =>
      match st.children[idx]? with
      | some (.held _) =>
          if decide (st.parent ≠ .exclusive_drain) && isHealthSampleClean cfg smp then
            some { st with children := setAt st.children idx .clean_free }
          else none
      | _ => none
  | .releaseChildDirtyStagePending idx smp =>
      match st.children[idx]? with
      | some (.held _) =>
          if decide (st.parent ≠ .exclusive_drain) && !isHealthSampleClean cfg smp then
            some { st with children := setAt st.children idx (.pending_taint st.r_cas) }
          else none
      | _ => none
  | .releaseSharedParent =>
      if decide (st.parent = .shared_parent) && decide (st.parent_direct_taint = false) && checkAllClean st.children then
        some { st with parent := .clean_free }
      else none
  | .reapChildStagePending idx clk_peer =>
      match st.children[idx]? with
      | some (.held exp) =>
          if decide (st.parent ≠ .exclusive_drain) &&
             checkClockWithinSkew st.t_phys clk_peer st.delta_clk &&
             decide (exp ≤ clk_peer) then
            some { st with children := setAt st.children idx (.pending_taint st.r_cas) }
          else none
      | _ => none
  | .reconcileCasConflict idx =>
      match st.children[idx]? with
      | some (.pending_taint rem) =>
          if decide (st.parent ≠ .exclusive_drain) && decide (0 < rem) then
            some { st with children := setAt st.children idx (.pending_taint (rem - 1)) }
          else none
      | _ => none
  | .reconcilePendingChild idx =>
      match st.children[idx]? with
      | some (.pending_taint _) =>
          if decide (st.parent ≠ .exclusive_drain) then
            some {
              st with
              parent := .tainted_recovery
              parent_direct_taint := true
              children := setAt st.children idx .tainted_recovery
            }
          else none
      | _ => none
  | .recoverTaintedChild idx smp =>
      match st.children[idx]? with
      | some .tainted_recovery =>
          if decide (st.parent ≠ .exclusive_drain) && isHealthSampleClean cfg smp then
            some { st with children := setAt st.children idx .clean_free }
          else none
      | _ => none
  | .clearParentTaint smp =>
      if decide (st.parent ≠ .exclusive_drain) &&
         decide (st.parent_direct_taint = true) &&
         checkAllClean st.children &&
         isHealthSampleClean cfg smp then
        some { st with parent := .clean_free, parent_direct_taint := false }
      else none
  | .admitExclusiveDrain =>
      if decide (st.parent ≠ .exclusive_drain) &&
         decide (st.parent ≠ .tainted_recovery) &&
         checkAllClean st.children &&
         decide (st.parent_direct_taint = false) then
        some { st with global_fence := st.global_fence + 1, parent := .exclusive_drain }
      else none
  | .releaseExclusiveDrain smp =>
      if decide (st.parent = .exclusive_drain) &&
         checkAllClean st.children &&
         decide (st.parent_direct_taint = false) &&
         isHealthSampleClean cfg smp then
        some { st with parent := .clean_free }
      else none
  | .releaseExclusiveDrainTainted smp =>
      if decide (st.parent = .exclusive_drain) &&
         checkAllClean st.children &&
         decide (st.parent_direct_taint = false) &&
         !isHealthSampleClean cfg smp then
        some {
          st with
          global_fence := st.global_fence + 1
          parent := .tainted_recovery
          parent_direct_taint := true
        }
      else none

/-- Health-gated labeled step relation mirroring `ProductStep` with explicit `HealthThresholds` checks. -/
inductive ProductActionStep (cfg : HealthThresholds) : ProductState → ProductAction → ProductState → Prop where
  | advance_phys_clock (st : ProductState) (dt : Nat) :
      ProductActionStep cfg st (.advancePhysClock dt) { st with t_phys := st.t_phys + dt }
  | tick_global_fence (st : ProductState) :
      ProductActionStep cfg st .tickGlobalFence { st with global_fence := st.global_fence + 1 }
  | claim_manifest (st : ProductState) (res_id cid clk_owner ttl_ns : Nat)
      (h_none : lookupManifest st.manifests res_id = none)
      (h_skew : ClockWithinSkew st.t_phys clk_owner st.delta_clk)
      (h_ttl_skew : 2 * st.delta_clk < ttl_ns) :
      ProductActionStep cfg st (.claimManifest res_id cid clk_owner ttl_ns) {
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
      ProductActionStep cfg st (.releaseManifest res_id cid ptok) {
        st with
        manifests := removeManifest st.manifests res_id
        retired_leases := { res_id := res_id, owner_cid := l.owner_cid, tok := l.tok, expires_ns := l.expires_ns, voluntary := true } :: st.retired_leases
      }
  | reap_expired_manifest (st : ProductState) (res_id : Nat) (l : ActiveManifestLease) (clk_peer : Nat)
      (h_some : lookupManifest st.manifests res_id = some l)
      (h_skew : ClockWithinSkew st.t_phys clk_peer st.delta_clk)
      (h_expired : l.expires_ns ≤ clk_peer) :
      ProductActionStep cfg st (.reapExpiredManifest res_id clk_peer) {
        st with
        manifests := removeManifest st.manifests res_id
        retired_leases := { res_id := res_id, owner_cid := l.owner_cid, tok := l.tok, expires_ns := l.expires_ns, voluntary := false } :: st.retired_leases
      }
  | acquire_merge_queue (st : ProductState) (cid clk_owner ttl_ns : Nat)
      (h_none : st.merge_queue_owner = none)
      (h_skew : ClockWithinSkew st.t_phys clk_owner st.delta_clk)
      (h_ttl_skew : 2 * st.delta_clk < ttl_ns) :
      ProductActionStep cfg st (.acquireMergeQueue cid clk_owner ttl_ns) {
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
      ProductActionStep cfg st (.releaseMergeQueue cid) { st with merge_queue_owner := none }
  | reap_expired_merge_queue (st : ProductState) (mq : MergeQueueLease) (clk_peer : Nat)
      (h_some : st.merge_queue_owner = some mq)
      (h_skew : ClockWithinSkew st.t_phys clk_peer st.delta_clk)
      (h_expired : mq.expires_ns ≤ clk_peer) :
      ProductActionStep cfg st (.reapExpiredMergeQueue clk_peer) { st with merge_queue_owner := none }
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
      ProductActionStep cfg st (.coupledMergeCommit res_id cid presented_tok observed_base new_sha clk_owner) {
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
      ProductActionStep cfg st (.claimChild idx clk_owner ttl_ns) {
        st with
        global_fence := st.global_fence + 1
        parent := .shared_parent
        children := setAt st.children idx (.held (clk_owner + ttl_ns))
      }
  | release_child (st : ProductState) (idx exp : Nat) (smp : HealthSample)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.held exp))
      (h_clean : isHealthSampleClean cfg smp = true) :
      ProductActionStep cfg st (.releaseChild idx smp) { st with children := setAt st.children idx .clean_free }
  | release_child_dirty_stage_pending (st : ProductState) (idx exp : Nat) (smp : HealthSample)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.held exp))
      (h_dirty : isHealthSampleClean cfg smp = false) :
      ProductActionStep cfg st (.releaseChildDirtyStagePending idx smp) { st with children := setAt st.children idx (.pending_taint st.r_cas) }
  | release_shared_parent (st : ProductState)
      (h_sp : st.parent = .shared_parent)
      (h_no_dir : st.parent_direct_taint = false)
      (h_all_clean : AllClean st.children) :
      ProductActionStep cfg st .releaseSharedParent { st with parent := .clean_free }
  | reap_child_stage_pending (st : ProductState) (idx exp clk_peer : Nat)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.held exp))
      (h_skew : ClockWithinSkew st.t_phys clk_peer st.delta_clk)
      (h_expired : exp ≤ clk_peer) :
      ProductActionStep cfg st (.reapChildStagePending idx clk_peer) { st with children := setAt st.children idx (.pending_taint st.r_cas) }
  | reconcile_cas_conflict (st : ProductState) (idx rem : Nat)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.pending_taint rem))
      (h_pos : 0 < rem) :
      ProductActionStep cfg st (.reconcileCasConflict idx) { st with children := setAt st.children idx (.pending_taint (rem - 1)) }
  | reconcile_pending_child (st : ProductState) (idx rem : Nat)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some (.pending_taint rem)) :
      ProductActionStep cfg st (.reconcilePendingChild idx) {
        st with
        parent := .tainted_recovery
        parent_direct_taint := true
        children := setAt st.children idx .tainted_recovery
      }
  | recover_tainted_child (st : ProductState) (idx : Nat) (smp : HealthSample)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_get : st.children[idx]? = some .tainted_recovery)
      (h_clean : isHealthSampleClean cfg smp = true) :
      ProductActionStep cfg st (.recoverTaintedChild idx smp) { st with children := setAt st.children idx .clean_free }
  | clear_parent_taint (st : ProductState) (smp : HealthSample)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_dir : st.parent_direct_taint = true)
      (h_all_clean : AllClean st.children)
      (h_clean : isHealthSampleClean cfg smp = true) :
      ProductActionStep cfg st (.clearParentTaint smp) { st with parent := .clean_free, parent_direct_taint := false }
  | admit_exclusive_drain (st : ProductState)
      (h_nd : st.parent ≠ .exclusive_drain)
      (h_nt : st.parent ≠ .tainted_recovery)
      (h_all_clean : AllClean st.children)
      (h_no_dir : st.parent_direct_taint = false) :
      ProductActionStep cfg st .admitExclusiveDrain { st with global_fence := st.global_fence + 1, parent := .exclusive_drain }
  | release_exclusive_drain (st : ProductState) (smp : HealthSample)
      (h_ed : st.parent = .exclusive_drain)
      (h_all_clean : AllClean st.children)
      (h_no_dir : st.parent_direct_taint = false)
      (h_clean : isHealthSampleClean cfg smp = true) :
      ProductActionStep cfg st (.releaseExclusiveDrain smp) { st with parent := .clean_free }
  | release_exclusive_drain_tainted (st : ProductState) (smp : HealthSample)
      (h_ed : st.parent = .exclusive_drain)
      (h_all_clean : AllClean st.children)
      (h_no_dir : st.parent_direct_taint = false)
      (h_dirty : isHealthSampleClean cfg smp = false) :
      ProductActionStep cfg st (.releaseExclusiveDrainTainted smp) {
        st with
        global_fence := st.global_fence + 1
        parent := .tainted_recovery
        parent_direct_taint := true
      }

/-- Computable single-step conformance validator. -/
def checkProductStep (cfg : HealthThresholds) (s : ProductState) (a : ProductAction) (s' : ProductState) : Bool :=
  execProductAction cfg s a == some s'

/-- Computable multi-step trace conformance validator. -/
def checkProductTrace (cfg : HealthThresholds) :
    ProductState → List (ProductAction × ProductState) → Bool
  | _, [] => true
  | s, (a, s') :: rest => checkProductStep cfg s a s' && checkProductTrace cfg s' rest

/-- Inductive validity predicate for a trace of `(ProductAction × ProductState)` pairs. -/
inductive ProductTraceValid (cfg : HealthThresholds) :
    ProductState → List (ProductAction × ProductState) → Prop where
  | nil (s : ProductState) : ProductTraceValid cfg s []
  | cons {s s' : ProductState} {a : ProductAction} {rest : List (ProductAction × ProductState)}
      (h_step : ProductActionStep cfg s a s')
      (h_rest : ProductTraceValid cfg s' rest) :
      ProductTraceValid cfg s ((a, s') :: rest)

/-- Final state reached at the end of a trace (or `s0` if empty). -/
def traceLastState (s0 : ProductState) : List (ProductAction × ProductState) → ProductState
  | [] => s0
  | (_, s1) :: rest => traceLastState s1 rest

private theorem checkClockWithinSkew_iff (t_phys clk delta_clk : Nat) :
    checkClockWithinSkew t_phys clk delta_clk = true ↔ ClockWithinSkew t_phys clk delta_clk := by
  unfold checkClockWithinSkew ClockWithinSkew
  simp [Bool.and_eq_true, decide_eq_true_eq]

private theorem checkAllClean_iff (xs : List ChildMode) :
    checkAllClean xs = true ↔ AllClean xs := by
  unfold checkAllClean AllClean
  simp [List.all_eq_true]

private theorem checkNoChildTaintedOrPending_iff (xs : List ChildMode) :
    checkNoChildTaintedOrPending xs = true ↔ NoChildTaintedOrPending xs := by
  unfold checkNoChildTaintedOrPending NoChildTaintedOrPending HasTaintedOrPending
  constructor
  · intro h htp
    have hall := List.all_eq_true.mp h
    rcases htp with ht | ⟨rem, hp⟩
    · have hc := hall _ ht; simp at hc
    · have hc := hall _ hp; simp at hc
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    cases c with
    | clean_free => rfl
    | held _ => rfl
    | pending_taint rem => exact False.elim (h (Or.inr ⟨rem, hc⟩))
    | tainted_recovery => exact False.elim (h (Or.inl hc))

private theorem checkNoHeld_iff (xs : List ChildMode) :
    checkNoHeld xs = true ↔ ¬ HasHeld xs := by
  unfold checkNoHeld HasHeld
  constructor
  · intro h hh
    have hall := List.all_eq_true.mp h
    rcases hh with ⟨exp, hm⟩
    have hc := hall _ hm; simp at hc
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    cases c with
    | clean_free => rfl
    | held exp => exact False.elim (h ⟨exp, hc⟩)
    | pending_taint _ => rfl
    | tainted_recovery => rfl

private theorem checkChildrenCasBounded_iff (r_cas : Nat) (xs : List ChildMode) :
    checkChildrenCasBounded r_cas xs = true ↔ ChildrenCasBounded r_cas xs := by
  unfold checkChildrenCasBounded ChildrenCasBounded
  constructor
  · intro h rem hm
    have hc := (List.all_eq_true.mp h) _ hm
    simpa using hc
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    cases c with
    | pending_taint rem => exact decide_eq_true (h rem hc)
    | clean_free => rfl
    | held _ => rfl
    | tainted_recovery => rfl

private theorem checkHeldChildrenSkewSafe_iff (delta_clk : Nat) (xs : List ChildMode) :
    checkHeldChildrenSkewSafe delta_clk xs = true ↔ HeldChildrenSkewSafe delta_clk xs := by
  unfold checkHeldChildrenSkewSafe HeldChildrenSkewSafe
  constructor
  · intro h exp hm
    have hc := (List.all_eq_true.mp h) _ hm
    simpa using hc
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    cases c with
    | held exp => exact decide_eq_true (h exp hc)
    | clean_free => rfl
    | pending_taint _ => rfl
    | tainted_recovery => rfl

private theorem checkCommitsChainStrict_iff (cur_tip : Nat) (cs : List CoupledMergeCommit) :
    checkCommitsChainStrict cur_tip cs = true ↔ CommitsChainStrict cur_tip cs := by
  induction cs generalizing cur_tip with
  | nil => simp [checkCommitsChainStrict, CommitsChainStrict]
  | cons c rest ih =>
    simp [checkCommitsChainStrict, CommitsChainStrict, Bool.and_eq_true, decide_eq_true_eq, ih, and_assoc]

private theorem checkCoupledCommitValid_iff (delta_clk tip_now gf_now : Nat) (c : CoupledMergeCommit) :
    checkCoupledCommitValid delta_clk tip_now gf_now c = true ↔
      CoupledCommitValid delta_clk tip_now gf_now c := by
  unfold checkCoupledCommitValid CoupledCommitValid
  simp [Bool.and_eq_true, decide_eq_true_eq, checkNoChildTaintedOrPending_iff, and_assoc]

private theorem checkProductInv_iff (st : ProductState) :
    checkProductInv st = true ↔ ProductSafeInv st := by
  have h_ml_iff :
      st.manifests.all (fun p =>
        decide (0 < p.2.tok) &&
        decide (p.2.tok ≤ st.global_fence) &&
        decide (0 < p.2.file_sha) &&
        decide (2 * st.delta_clk < p.2.expires_ns - p.2.acquired_ns) &&
        st.retired_leases.all (fun r => !decide (r.res_id = p.1) || decide (r.tok < p.2.tok))) = true ↔
      (∀ p ∈ st.manifests,
        0 < p.2.tok ∧ p.2.tok ≤ st.global_fence ∧ 0 < p.2.file_sha ∧
        2 * st.delta_clk < p.2.expires_ns - p.2.acquired_ns ∧
        ∀ r ∈ st.retired_leases, r.res_id = p.1 → r.tok < p.2.tok) := by
    simp [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
    constructor
    · intro h a b hab
      rcases h a b hab with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, fun r hr hreq => ?_⟩
      rcases h5 r hr with hne | hlt
      · exact False.elim (hne hreq)
      · exact hlt
    · intro h a b hab
      rcases h a b hab with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, fun r hr => ?_⟩
      by_cases hreq : r.res_id = a
      · exact Or.inr (h5 r hr hreq)
      · exact Or.inl hreq
  have h_ret_iff :
      st.retired_leases.all (fun r =>
        decide (0 < r.tok) &&
        decide (r.tok ≤ st.global_fence) &&
        (r.voluntary || decide (r.expires_ns ≤ st.t_phys + st.delta_clk))) = true ↔
      (∀ r ∈ st.retired_leases,
        0 < r.tok ∧ r.tok ≤ st.global_fence ∧
        (r.voluntary = false → r.expires_ns ≤ st.t_phys + st.delta_clk)) := by
    simp [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
    constructor
    · intro h r hr
      rcases h r hr with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun hv => ?_⟩
      rcases h3 with ht | hle
      · rw [hv] at ht; cases ht
      · exact hle
    · intro h r hr
      rcases h r hr with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      cases hv : r.voluntary with
      | true => exact Or.inl rfl
      | false => exact Or.inr (h3 hv)
  have h_mq_iff :
      (match st.merge_queue_owner with
       | none => true
       | some mq =>
           decide (0 < mq.fencing_token) &&
           decide (mq.fencing_token ≤ st.global_fence) &&
           decide (2 * st.delta_clk < mq.expires_ns - mq.acquired_ns)) = true ↔
      (∀ mq, st.merge_queue_owner = some mq →
        0 < mq.fencing_token ∧ mq.fencing_token ≤ st.global_fence ∧
        2 * st.delta_clk < mq.expires_ns - mq.acquired_ns) := by
    cases hmq : st.merge_queue_owner with
    | none => simp
    | some mq0 =>
      simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have h_ed_iff :
      (!decide (st.parent = .exclusive_drain) || (checkAllClean st.children && decide (st.parent_direct_taint = false))) = true ↔
      (st.parent = .exclusive_drain → AllClean st.children ∧ st.parent_direct_taint = false) := by
    by_cases hed : st.parent = .exclusive_drain
    · simp [hed, Bool.and_eq_true, checkAllClean_iff]
    · simp [hed]
  have h_tr_iff :
      (decide (st.parent = .tainted_recovery) == st.parent_direct_taint) = true ↔
      (st.parent = .tainted_recovery ↔ st.parent_direct_taint = true) := by
    cases st.parent_direct_taint <;> by_cases htr : st.parent = .tainted_recovery <;> simp [htr]
  have h_tp_iff :
      (checkNoChildTaintedOrPending st.children || decide (st.parent ≠ .exclusive_drain)) = true ↔
      (HasTaintedOrPending st.children → st.parent ≠ .exclusive_drain) := by
    cases hnc : checkNoChildTaintedOrPending st.children with
    | true =>
      have hno : ¬ HasTaintedOrPending st.children := (checkNoChildTaintedOrPending_iff _).mp hnc
      simp [hno]
    | false =>
      have hhas : HasTaintedOrPending st.children := by
        apply Classical.byContradiction
        intro hno
        have ht := (checkNoChildTaintedOrPending_iff _).mpr hno
        rw [hnc] at ht; cases ht
      simp [hhas]
  have h_hh_iff :
      (checkNoHeld st.children || decide (st.parent ≠ .exclusive_drain)) = true ↔
      (HasHeld st.children → st.parent ≠ .exclusive_drain) := by
    cases hnh : checkNoHeld st.children with
    | true =>
      have hno : ¬ HasHeld st.children := (checkNoHeld_iff _).mp hnh
      simp [hno]
    | false =>
      have hhas : HasHeld st.children := by
        apply Classical.byContradiction
        intro hno
        have ht := (checkNoHeld_iff _).mpr hno
        rw [hnh] at ht; cases ht
      simp [hhas]
  have h_cf_iff :
      (!decide (st.parent = .clean_free) || (checkAllClean st.children && decide (st.parent_direct_taint = false))) = true ↔
      (st.parent = .clean_free → AllClean st.children ∧ st.parent_direct_taint = false) := by
    by_cases hcf : st.parent = .clean_free
    · simp [hcf, Bool.and_eq_true, checkAllClean_iff]
    · simp [hcf]
  unfold checkProductInv ProductSafeInv
  simp only [Bool.and_eq_true, decide_eq_true_eq, manifestIdsDistinctBool_iff, h_ml_iff, h_ret_iff,
    h_mq_iff, List.all_eq_true, checkCoupledCommitValid_iff, checkCommitsChainStrict_iff,
    h_ed_iff, h_tr_iff, checkChildrenCasBounded_iff, checkHeldChildrenSkewSafe_iff,
    h_tp_iff, h_hh_iff, h_cf_iff, and_assoc]

private theorem productActionStep_to_productStep {cfg : HealthThresholds} {s s' : ProductState} {a : ProductAction}
    (h : ProductActionStep cfg s a s') : ProductStep s s' := by
  cases h with
  | advance_phys_clock dt => exact ProductStep.advance_phys_clock s dt
  | tick_global_fence => exact ProductStep.tick_global_fence s
  | claim_manifest res_id cid clk_owner ttl_ns h1 h2 h3 =>
      exact ProductStep.claim_manifest s res_id cid clk_owner ttl_ns h1 h2 h3
  | release_manifest res_id l cid ptok h1 h2 h3 h4 =>
      exact ProductStep.release_manifest s res_id l cid ptok h1 h2 h3 h4
  | reap_expired_manifest res_id l clk_peer h1 h2 h3 =>
      exact ProductStep.reap_expired_manifest s res_id l clk_peer h1 h2 h3
  | acquire_merge_queue cid clk_owner ttl_ns h1 h2 h3 =>
      exact ProductStep.acquire_merge_queue s cid clk_owner ttl_ns h1 h2 h3
  | release_merge_queue mq cid h1 h2 =>
      exact ProductStep.release_merge_queue s mq cid h1 h2
  | reap_expired_merge_queue mq clk_peer h1 h2 h3 =>
      exact ProductStep.reap_expired_merge_queue s mq clk_peer h1 h2 h3
  | coupled_merge_commit mq res_id l cid ptok obase nsha clk_owner h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact ProductStep.coupled_merge_commit s mq res_id l cid ptok obase nsha clk_owner h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  | claim_child idx clk_owner ttl_ns h1 h2 h3 h4 h5 =>
      exact ProductStep.claim_child s idx clk_owner ttl_ns h1 h2 h3 h4 h5
  | release_child idx exp _ h1 h2 _ =>
      exact ProductStep.release_child s idx exp h1 h2
  | release_child_dirty_stage_pending idx exp _ h1 h2 _ =>
      exact ProductStep.release_child_dirty_stage_pending s idx exp h1 h2
  | release_shared_parent h1 h2 h3 =>
      exact ProductStep.release_shared_parent s h1 h2 h3
  | reap_child_stage_pending idx exp clk_peer h1 h2 h3 h4 =>
      exact ProductStep.reap_child_stage_pending s idx exp clk_peer h1 h2 h3 h4
  | reconcile_cas_conflict idx rem h1 h2 h3 =>
      exact ProductStep.reconcile_cas_conflict s idx rem h1 h2 h3
  | reconcile_pending_child idx rem h1 h2 =>
      exact ProductStep.reconcile_pending_child s idx rem h1 h2
  | recover_tainted_child idx _ h1 h2 _ =>
      exact ProductStep.recover_tainted_child s idx h1 h2
  | clear_parent_taint _ h1 h2 h3 _ =>
      exact ProductStep.clear_parent_taint s h1 h2 h3
  | admit_exclusive_drain h1 h2 h3 h4 =>
      exact ProductStep.admit_exclusive_drain s h1 h2 h3 h4
  | release_exclusive_drain _ h1 h2 h3 _ =>
      exact ProductStep.release_exclusive_drain s h1 h2 h3
  | release_exclusive_drain_tainted _ h1 h2 h3 _ =>
      exact ProductStep.release_exclusive_drain_tainted s h1 h2 h3

private theorem checkProductStep_iff (cfg : HealthThresholds) (s : ProductState) (a : ProductAction) (s' : ProductState) :
    checkProductStep cfg s a s' = true ↔ ProductActionStep cfg s a s' := by
  unfold checkProductStep
  rw [beq_iff_eq]
  constructor
  · intro h_eq
    cases a with
    | advancePhysClock dt =>
      simp [execProductAction] at h_eq; subst h_eq
      exact ProductActionStep.advance_phys_clock s dt
    | tickGlobalFence =>
      simp [execProductAction] at h_eq; subst h_eq
      exact ProductActionStep.tick_global_fence s
    | claimManifest res_id cid clk_owner ttl_ns =>
      unfold execProductAction at h_eq
      cases hl : lookupManifest s.manifests res_id with
      | some _ => simp [hl] at h_eq
      | none =>
        simp [hl] at h_eq
        rcases h_eq with ⟨⟨h1, h2⟩, h3⟩
        subst h3
        exact ProductActionStep.claim_manifest s res_id cid clk_owner ttl_ns hl
          ((checkClockWithinSkew_iff _ _ _).mp h1) h2
    | releaseManifest res_id cid ptok =>
      unfold execProductAction at h_eq
      cases hl : lookupManifest s.manifests res_id with
      | none => simp [hl] at h_eq
      | some l =>
        simp [hl] at h_eq
        rcases h_eq with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        subst h4
        exact ProductActionStep.release_manifest s res_id l cid ptok hl h1 h2 h3
    | reapExpiredManifest res_id clk_peer =>
      unfold execProductAction at h_eq
      cases hl : lookupManifest s.manifests res_id with
      | none => simp [hl] at h_eq
      | some l =>
        simp [hl] at h_eq
        rcases h_eq with ⟨⟨h1, h2⟩, h3⟩
        subst h3
        exact ProductActionStep.reap_expired_manifest s res_id l clk_peer hl
          ((checkClockWithinSkew_iff _ _ _).mp h1) h2
    | acquireMergeQueue cid clk_owner ttl_ns =>
      unfold execProductAction at h_eq
      cases hq : s.merge_queue_owner with
      | some _ => simp [hq] at h_eq
      | none =>
        simp [hq] at h_eq
        rcases h_eq with ⟨⟨h1, h2⟩, h3⟩
        subst h3
        exact ProductActionStep.acquire_merge_queue s cid clk_owner ttl_ns hq
          ((checkClockWithinSkew_iff _ _ _).mp h1) h2
    | releaseMergeQueue cid =>
      unfold execProductAction at h_eq
      cases hq : s.merge_queue_owner with
      | none => simp [hq] at h_eq
      | some mq =>
        simp [hq] at h_eq
        rcases h_eq with ⟨h1, h2⟩
        subst h2
        exact ProductActionStep.release_merge_queue s mq cid hq h1
    | reapExpiredMergeQueue clk_peer =>
      unfold execProductAction at h_eq
      cases hq : s.merge_queue_owner with
      | none => simp [hq] at h_eq
      | some mq =>
        simp [hq] at h_eq
        rcases h_eq with ⟨⟨h1, h2⟩, h3⟩
        subst h3
        exact ProductActionStep.reap_expired_merge_queue s mq clk_peer hq
          ((checkClockWithinSkew_iff _ _ _).mp h1) h2
    | coupledMergeCommit res_id cid ptok obase nsha clk_owner =>
      unfold execProductAction at h_eq
      cases hq : s.merge_queue_owner with
      | none => simp [hq] at h_eq
      | some mq =>
        cases hl : lookupManifest s.manifests res_id with
        | none => simp [hq, hl] at h_eq
        | some l =>
          simp [hq, hl] at h_eq
          rcases h_eq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
          subst h15
          have h_step := ProductActionStep.coupled_merge_commit (cfg := cfg) s mq res_id l cid ptok obase nsha clk_owner
            hq h1 hl h2 h3 h4 h5 h6 h7
            ((checkClockWithinSkew_iff _ _ _).mp h8)
            h9
            ((allOwnerLeasesSafeStop_iff _ _ _ _).mp h10)
            h11 h12 h13
            ((checkNoChildTaintedOrPending_iff _).mp h14)
          simpa [hq] using h_step
    | claimChild idx clk_owner ttl_ns =>
      unfold execProductAction at h_eq
      cases hg : s.children[idx]? with
      | none => simp [hg] at h_eq
      | some c =>
        cases c with
        | clean_free =>
          simp [hg] at h_eq
          rcases h_eq with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
          subst h5
          exact ProductActionStep.claim_child s idx clk_owner ttl_ns h1 h2 hg
            ((checkClockWithinSkew_iff _ _ _).mp h3) h4
        | held _ => simp [hg] at h_eq
        | pending_taint _ => simp [hg] at h_eq
        | tainted_recovery => simp [hg] at h_eq
    | releaseChild idx smp =>
      unfold execProductAction at h_eq
      cases hg : s.children[idx]? with
      | none => simp [hg] at h_eq
      | some c =>
        cases c with
        | held exp =>
          simp [hg] at h_eq
          rcases h_eq with ⟨⟨h1, h2⟩, h3⟩
          subst h3
          exact ProductActionStep.release_child s idx exp smp h1 hg h2
        | clean_free => simp [hg] at h_eq
        | pending_taint _ => simp [hg] at h_eq
        | tainted_recovery => simp [hg] at h_eq
    | releaseChildDirtyStagePending idx smp =>
      unfold execProductAction at h_eq
      cases hg : s.children[idx]? with
      | none => simp [hg] at h_eq
      | some c =>
        cases c with
        | held exp =>
          simp [hg] at h_eq
          rcases h_eq with ⟨⟨h1, h2⟩, h3⟩
          subst h3
          exact ProductActionStep.release_child_dirty_stage_pending s idx exp smp h1 hg h2
        | clean_free => simp [hg] at h_eq
        | pending_taint _ => simp [hg] at h_eq
        | tainted_recovery => simp [hg] at h_eq
    | releaseSharedParent =>
      unfold execProductAction at h_eq
      simp at h_eq
      rcases h_eq with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      subst h4
      exact ProductActionStep.release_shared_parent s h1 h2 ((checkAllClean_iff _).mp h3)
    | reapChildStagePending idx clk_peer =>
      unfold execProductAction at h_eq
      cases hg : s.children[idx]? with
      | none => simp [hg] at h_eq
      | some c =>
        cases c with
        | held exp =>
          simp [hg] at h_eq
          rcases h_eq with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          subst h4
          exact ProductActionStep.reap_child_stage_pending s idx exp clk_peer h1 hg
            ((checkClockWithinSkew_iff _ _ _).mp h2) h3
        | clean_free => simp [hg] at h_eq
        | pending_taint _ => simp [hg] at h_eq
        | tainted_recovery => simp [hg] at h_eq
    | reconcileCasConflict idx =>
      unfold execProductAction at h_eq
      cases hg : s.children[idx]? with
      | none => simp [hg] at h_eq
      | some c =>
        cases c with
        | pending_taint rem =>
          simp [hg] at h_eq
          rcases h_eq with ⟨⟨h1, h2⟩, h3⟩
          subst h3
          exact ProductActionStep.reconcile_cas_conflict s idx rem h1 hg h2
        | clean_free => simp [hg] at h_eq
        | held _ => simp [hg] at h_eq
        | tainted_recovery => simp [hg] at h_eq
    | reconcilePendingChild idx =>
      unfold execProductAction at h_eq
      cases hg : s.children[idx]? with
      | none => simp [hg] at h_eq
      | some c =>
        cases c with
        | pending_taint rem =>
          simp [hg] at h_eq
          rcases h_eq with ⟨h1, h2⟩
          subst h2
          exact ProductActionStep.reconcile_pending_child s idx rem h1 hg
        | clean_free => simp [hg] at h_eq
        | held _ => simp [hg] at h_eq
        | tainted_recovery => simp [hg] at h_eq
    | recoverTaintedChild idx smp =>
      unfold execProductAction at h_eq
      cases hg : s.children[idx]? with
      | none => simp [hg] at h_eq
      | some c =>
        cases c with
        | tainted_recovery =>
          simp [hg] at h_eq
          rcases h_eq with ⟨⟨h1, h2⟩, h3⟩
          subst h3
          exact ProductActionStep.recover_tainted_child s idx smp h1 hg h2
        | clean_free => simp [hg] at h_eq
        | held _ => simp [hg] at h_eq
        | pending_taint _ => simp [hg] at h_eq
    | clearParentTaint smp =>
      unfold execProductAction at h_eq
      simp at h_eq
      rcases h_eq with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      subst h5
      exact ProductActionStep.clear_parent_taint s smp h1 h2 ((checkAllClean_iff _).mp h3) h4
    | admitExclusiveDrain =>
      unfold execProductAction at h_eq
      simp at h_eq
      rcases h_eq with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      subst h5
      exact ProductActionStep.admit_exclusive_drain s h1 h2 ((checkAllClean_iff _).mp h3) h4
    | releaseExclusiveDrain smp =>
      unfold execProductAction at h_eq
      simp at h_eq
      rcases h_eq with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      subst h5
      exact ProductActionStep.release_exclusive_drain s smp h1 ((checkAllClean_iff _).mp h2) h3 h4
    | releaseExclusiveDrainTainted smp =>
      unfold execProductAction at h_eq
      simp at h_eq
      rcases h_eq with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      subst h5
      exact ProductActionStep.release_exclusive_drain_tainted s smp h1 ((checkAllClean_iff _).mp h2) h3 h4
  · intro h_step
    cases h_step with
    | advance_phys_clock dt => rfl
    | tick_global_fence => rfl
    | claim_manifest res_id cid clk_owner ttl_ns h1 h2 h3 =>
      simp [execProductAction, h1, (checkClockWithinSkew_iff _ _ _).mpr h2, h3]
    | release_manifest res_id l cid ptok h1 h2 h3 h4 =>
      simp [execProductAction, h1, h2, h3, h4]
    | reap_expired_manifest res_id l clk_peer h1 h2 h3 =>
      simp [execProductAction, h1, (checkClockWithinSkew_iff _ _ _).mpr h2, h3]
    | acquire_merge_queue cid clk_owner ttl_ns h1 h2 h3 =>
      simp [execProductAction, h1, (checkClockWithinSkew_iff _ _ _).mpr h2, h3]
    | release_merge_queue mq cid h1 h2 =>
      simp [execProductAction, h1, h2]
    | reap_expired_merge_queue mq clk_peer h1 h2 h3 =>
      simp [execProductAction, h1, (checkClockWithinSkew_iff _ _ _).mpr h2, h3]
    | coupled_merge_commit mq res_id l cid ptok obase nsha clk_owner h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      simp [execProductAction, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        (checkClockWithinSkew_iff _ _ _).mpr h10, h11,
        (allOwnerLeasesSafeStop_iff _ _ _ _).mpr h12, h13, h14, h15,
        (checkNoChildTaintedOrPending_iff _).mpr h16]
    | claim_child idx clk_owner ttl_ns h1 h2 h3 h4 h5 =>
      have h1b : (decide (s.parent = .clean_free) || decide (s.parent = .shared_parent)) = true := by
        rcases h1 with ha | hb
        · simp [ha]
        · simp [hb]
      simp [execProductAction, h3, h1b, h2, (checkClockWithinSkew_iff _ _ _).mpr h4, h5]
    | release_child idx exp smp h1 h2 h3 =>
      simp [execProductAction, h2, h1, h3]
    | release_child_dirty_stage_pending idx exp smp h1 h2 h3 =>
      simp [execProductAction, h2, h1, h3]
    | release_shared_parent h1 h2 h3 =>
      simp [execProductAction, h1, h2, (checkAllClean_iff _).mpr h3]
    | reap_child_stage_pending idx exp clk_peer h1 h2 h3 h4 =>
      simp [execProductAction, h2, h1, (checkClockWithinSkew_iff _ _ _).mpr h3, h4]
    | reconcile_cas_conflict idx rem h1 h2 h3 =>
      simp [execProductAction, h2, h1, h3]
    | reconcile_pending_child idx rem h1 h2 =>
      simp [execProductAction, h2, h1]
    | recover_tainted_child idx smp h1 h2 h3 =>
      simp [execProductAction, h2, h1, h3]
    | clear_parent_taint smp h1 h2 h3 h4 =>
      simp [execProductAction, h1, h2, (checkAllClean_iff _).mpr h3, h4]
    | admit_exclusive_drain h1 h2 h3 h4 =>
      simp [execProductAction, h1, h2, (checkAllClean_iff _).mpr h3, h4]
    | release_exclusive_drain smp h1 h2 h3 h4 =>
      simp [execProductAction, h1, (checkAllClean_iff _).mpr h2, h3, h4]
    | release_exclusive_drain_tainted smp h1 h2 h3 h4 =>
      simp [execProductAction, h1, (checkAllClean_iff _).mpr h2, h3, h4]

private theorem checkProductTrace_iff (cfg : HealthThresholds) (s0 : ProductState)
    (tr : List (ProductAction × ProductState)) :
    checkProductTrace cfg s0 tr = true ↔ ProductTraceValid cfg s0 tr := by
  induction tr generalizing s0 with
  | nil =>
    constructor
    · intro _; exact ProductTraceValid.nil s0
    · intro _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, s1⟩
    unfold checkProductTrace
    simp only [Bool.and_eq_true, checkProductStep_iff, ih]
    constructor
    · rintro ⟨hs, hr⟩; exact ProductTraceValid.cons hs hr
    · intro hv; cases hv with | cons hs hr => exact ⟨hs, hr⟩

private theorem traceValid_implies_all_safe_and_star (cfg : HealthThresholds)
    (s0 : ProductState) (tr : List (ProductAction × ProductState))
    (h_inv0 : ProductSafeInv s0) (h_val : ProductTraceValid cfg s0 tr) :
    (∀ p ∈ tr, ProductSafeInv p.2 ∧ checkProductInv p.2 = true) ∧
    ProductStar s0 (traceLastState s0 tr) := by
  induction h_val with
  | nil s =>
    exact ⟨(fun _ h => by cases h), ProductStar.refl s⟩
  | @cons s s1 a rest h_step h_rest ih =>
    have h_pstep := productActionStep_to_productStep h_step
    have h_inv1 := (product_step_preserves_inv_and_mono h_inv0 h_pstep).1
    have h_sub := ih h_inv1
    refine ⟨?_, ProductStar.step h_pstep h_sub.2⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hin
    · exact ⟨h_inv1, (checkProductInv_iff s1).mpr h_inv1⟩
    · exact h_sub.1 p hin

/--
Theorem 14 (Verified Trace-Conformance Monitor Soundness, Completeness & Safety Propagation):
1. `checkProductInv s0 = true ↔ ProductSafeInv s0` (decidable invariant soundness & completeness).
2. `checkProductStep cfg s a s' = true ↔ ProductActionStep cfg s a s'` (step monitor soundness & completeness).
3. `checkProductTrace cfg s0 tr = true ↔ ProductTraceValid cfg s0 tr` (trace monitor soundness & completeness).
4. Whenever `checkProductInv s0 = true` and `checkProductTrace cfg s0 tr = true`, EVERY state in `tr`
   satisfies both `ProductSafeInv` and `checkProductInv = true`, and `ProductStar s0 (traceLastState s0 tr)` holds.
-/
theorem thm14_trace_monitor_sound_and_complete
    (cfg : HealthThresholds) (s0 : ProductState) (tr : List (ProductAction × ProductState)) :
    (checkProductInv s0 = true ↔ ProductSafeInv s0) ∧
    (∀ s a s', checkProductStep cfg s a s' = true ↔ ProductActionStep cfg s a s') ∧
    (checkProductTrace cfg s0 tr = true ↔ ProductTraceValid cfg s0 tr) ∧
    (checkProductInv s0 = true → checkProductTrace cfg s0 tr = true →
      (∀ p ∈ tr, ProductSafeInv p.2 ∧ checkProductInv p.2 = true) ∧
      ProductStar s0 (traceLastState s0 tr)) := by
  refine ⟨checkProductInv_iff s0, checkProductStep_iff cfg, checkProductTrace_iff cfg s0 tr, ?_⟩
  intro h_i0 h_tr
  exact traceValid_implies_all_safe_and_star cfg s0 tr
    ((checkProductInv_iff s0).mp h_i0)
    ((checkProductTrace_iff cfg s0 tr).mp h_tr)

end ConvMeshSpec
