/-
ConvMeshSpec/Witnesses.lean
===========================
Module 5 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Constructive compositional witnesses anchoring ALL 12 domain theorems
(`thm1`--`thm11b`) to concrete multi-step reachable traces matching the 4-axis
benchmark regime (`N=32`, `T=20`, `U=1`, `k=8`, `W=4`), live-PID protection,
lineage delegation, two-tier trust pinning, and zero-code `conv-mesh-diag/v1`
non-interference.
-/

import ConvMeshSpec.FencingAndOCC
import ConvMeshSpec.HierarchicalSlotsAndHealth
import ConvMeshSpec.MergeQueueAndDelegation
import ConvMeshSpec.MailboxCacheAndTrust

namespace ConvMeshSpec

/-- Canonical 20-turn KV-cache trace with 1 unread ask on turn 10 and 19 quiet turns. -/
private def axis3BenchmarkTurns : List TurnEvent :=
  List.replicate 10 { unread_asks := 0, has_conflict_notice := false } ++
  [{ unread_asks := 1, has_conflict_notice := false }] ++
  List.replicate 9 { unread_asks := 0, has_conflict_notice := false }

/-- Concrete 4-step manifest store trace: grant -> dead-PID reap -> expired reap -> OCC commit. -/
private def axis2cLease1Active : ManifestLease :=
  { owner_cid := 1, pid := 4242, fencing_token := 1
    file_sha256 := 100, acquired_ns := 10, expires_ns := 130 }
private def axis2cLease1 : ManifestLease :=
  { owner_cid := 1, pid := 4242, fencing_token := 1
    file_sha256 := 100, acquired_ns := 10, expires_ns := 50 }
private def axis2cLease2 : ManifestLease :=
  { owner_cid := 2, pid := 5000, fencing_token := 2
    file_sha256 := 100, acquired_ns := 50, expires_ns := 170 }
private def axis2cLease3 : ManifestLease :=
  { owner_cid := 3, pid := 6000, fencing_token := 3
    file_sha256 := 100, acquired_ns := 200, expires_ns := 320 }

private def axis2cSt0 : ManifestStoreState := ManifestStoreState.init 100
private def axis2cSt1 : ManifestStoreState :=
  { global_fence := 1
    clock_ns := 10
    current_sha256 := 100
    active_lease := some axis2cLease1Active
    closed_leases := []
    commits := [] }
private def axis2cSt2 : ManifestStoreState :=
  { global_fence := 2
    clock_ns := 50
    current_sha256 := 100
    active_lease := some axis2cLease2
    closed_leases := [axis2cLease1]
    commits := [] }
private def axis2cSt3 : ManifestStoreState :=
  { global_fence := 3
    clock_ns := 200
    current_sha256 := 100
    active_lease := some axis2cLease3
    closed_leases := [axis2cLease2, axis2cLease1]
    commits := [] }
private def axis2cSt4 : ManifestStoreState :=
  { global_fence := 3
    clock_ns := 200
    current_sha256 := 101
    active_lease := some axis2cLease3
    closed_leases := [axis2cLease2, axis2cLease1]
    commits := [{ owner_cid := 3, fencing_token := 3, observed_sha256 := 100, new_sha256 := 101 }] }

private theorem axis2c_reach1 : ManifestReachable axis2cSt0 axis2cSt1 :=
  ManifestReachable.step (ManifestReachable.refl _)
    (ManifestStep.grant_fresh axis2cSt0 1 4242 10 120 rfl (by decide) (by decide))

private theorem axis2c_reach02 : ManifestReachable axis2cSt0 axis2cSt2 :=
  ManifestReachable.step axis2c_reach1
    (ManifestStep.reap_and_grant axis2cSt1 axis2cLease1Active
      2 5000 50 120 false rfl (by decide) (Or.inr ⟨by decide, rfl⟩) (by decide))

private theorem axis2c_reach23 : ManifestReachable axis2cSt2 axis2cSt3 :=
  ManifestReachable.step (ManifestReachable.refl _)
    (ManifestStep.reap_and_grant axis2cSt2 axis2cLease2
      3 6000 200 120 true rfl (by decide) (Or.inl (by decide)) (by decide))

private theorem axis2c_reach34 : ManifestReachable axis2cSt3 axis2cSt4 :=
  ManifestReachable.step (ManifestReachable.refl _)
    (ManifestStep.commit_write axis2cSt3 3 3 100 101 rfl)

/-- Reachable depth-1 slot hierarchy trace: 2 concurrent child claims -> VRAM-leak release -> sticky taint. -/
private def benchHealthCfg : HealthThresholds :=
  { max_vram_delta_x100 := 500, min_ram_avail_mb := 6144 }
private def benchLeakSample : HealthSample :=
  { finite_ok := true, vram_delta_x100 := 240000, ram_avail_mb := 4096, custom_probe_ok := true }
private def benchCleanSample : HealthSample :=
  { finite_ok := true, vram_delta_x100 := 0, ram_avail_mb := 16384, custom_probe_ok := true }

private def treeHeld1 : SlotTreeState :=
  { parent_state := .held, active_children := 1, fencing_token := 1 }
private def treeHeld2 : SlotTreeState :=
  { parent_state := .held, active_children := 2, fencing_token := 2 }
private def treeTainted : SlotTreeState :=
  { parent_state := .taintedRecovery, active_children := 1, fencing_token := 3 }
private def treeStillTainted : SlotTreeState :=
  { parent_state := .taintedRecovery, active_children := 0, fencing_token := 4 }

private theorem tree_tainted_reach : TreeReachable SlotTreeState.init treeTainted := by
  have r1 : TreeReachable SlotTreeState.init treeHeld1 :=
    TreeReachable.step (TreeReachable.refl _) (TreeStep.claim_child SlotTreeState.init rfl)
  have r2 : TreeReachable SlotTreeState.init treeHeld2 :=
    TreeReachable.step r1 (TreeStep.claim_child treeHeld1 rfl)
  have h_rel : TreeStep treeHeld2 (.releaseChild benchHealthCfg benchLeakSample) treeTainted :=
    TreeStep.release_child treeHeld2 benchHealthCfg benchLeakSample (by decide) (by decide)
  exact TreeReachable.step r2 h_rel

private theorem tree_sticky_clean_sibling :
    TreeStep treeTainted (.releaseChild benchHealthCfg benchCleanSample) treeStillTainted :=
  TreeStep.release_child treeTainted benchHealthCfg benchCleanSample (by decide) (by decide)

/-- Concrete 4-worker serialized merge-queue trace advancing `tip` from 0 to 4 across distinct workers. -/
private def axis2dMq0 : MergeQueueState := MergeQueueState.init
private def axis2dMq1H : MergeQueueState := { tip := 0, merged_branches := [], queue_owner := some 1 }
private def axis2dMq1C : MergeQueueState := { tip := 1, merged_branches := [1], queue_owner := some 1 }
private def axis2dMq1 : MergeQueueState := { tip := 1, merged_branches := [1], queue_owner := none }
private def axis2dMq2H : MergeQueueState := { tip := 1, merged_branches := [1], queue_owner := some 2 }
private def axis2dMq2C : MergeQueueState := { tip := 2, merged_branches := [2, 1], queue_owner := some 2 }
private def axis2dMq2 : MergeQueueState := { tip := 2, merged_branches := [2, 1], queue_owner := none }
private def axis2dMq3H : MergeQueueState := { tip := 2, merged_branches := [2, 1], queue_owner := some 3 }
private def axis2dMq3C : MergeQueueState := { tip := 3, merged_branches := [3, 2, 1], queue_owner := some 3 }
private def axis2dMq3 : MergeQueueState := { tip := 3, merged_branches := [3, 2, 1], queue_owner := none }
private def axis2dMq4H : MergeQueueState := { tip := 3, merged_branches := [3, 2, 1], queue_owner := some 4 }
private def axis2dMq4 : MergeQueueState := { tip := 4, merged_branches := [4, 3, 2, 1], queue_owner := some 4 }

private theorem axis2d_reach02 : MergeReachable axis2dMq0 axis2dMq2 := by
  have r1a : MergeReachable axis2dMq0 axis2dMq1H :=
    MergeReachable.step (MergeReachable.refl _) (MergeStep.acquire axis2dMq0 1 rfl)
  have r1b : MergeReachable axis2dMq0 axis2dMq1C :=
    MergeReachable.step r1a (MergeStep.commit axis2dMq1H 1 1 0 false false true (by decide) rfl)
  have r1c : MergeReachable axis2dMq0 axis2dMq1 :=
    MergeReachable.step r1b (MergeStep.release axis2dMq1C 1 rfl)
  have r2a : MergeReachable axis2dMq0 axis2dMq2H :=
    MergeReachable.step r1c (MergeStep.acquire axis2dMq1 2 rfl)
  have r2b : MergeReachable axis2dMq0 axis2dMq2C :=
    MergeReachable.step r2a (MergeStep.commit axis2dMq2H 2 2 1 false false true (by decide) rfl)
  exact MergeReachable.step r2b (MergeStep.release axis2dMq2C 2 rfl)

private theorem axis2d_reach24 : MergeReachable axis2dMq2 axis2dMq4 := by
  have r3a : MergeReachable axis2dMq2 axis2dMq3H :=
    MergeReachable.step (MergeReachable.refl _) (MergeStep.acquire axis2dMq2 3 rfl)
  have r3b : MergeReachable axis2dMq2 axis2dMq3C :=
    MergeReachable.step r3a (MergeStep.commit axis2dMq3H 3 3 2 false false true (by decide) rfl)
  have r3c : MergeReachable axis2dMq2 axis2dMq3 :=
    MergeReachable.step r3b (MergeStep.release axis2dMq3C 3 rfl)
  have r4a : MergeReachable axis2dMq2 axis2dMq4H :=
    MergeReachable.step r3c (MergeStep.acquire axis2dMq3 4 rfl)
  exact MergeReachable.step r4a (MergeStep.commit axis2dMq4H 4 4 3 false false true (by decide) rfl)

/--
Witness 1: Compositional Four-Axis Benchmark Regime Witness.
Constructively instantiates Theorems 1--7, 9, and 10 on non-degenerate reachable executions:
  (a) Axis 2c distinct-lease mutual exclusion (`l1 != l2`), dead-PID & TTL reap, monotonic fencing (`tok 1 < 3`), and post-commit invalidation (`occWriteAdmitted = false`);
  (b) Axis 2b depth-1 `EXCLUSIVE_DRAIN` exclusion (`TreeReachable`) & Axis 4 reachable `TAINTED_RECOVERY`
      blocking `8/8` subsequent GPU jobs on a `2400 MB` VRAM leak (`vram_delta_x100 = 240000 > 500`) and remaining sticky across clean sibling release;
  (c) Axis 2d 4-worker serialized merge queue (`axis2dMq0 ->* axis2dMq2 ->* axis2dMq4`) reaching `tip = 4` with `4` distinct preserved branches;
  (d) Axis 3 KV-cache conservation (`19` quiet turns + `1` unread-once ask = `20`, `128` bytes vs `5860` bytes)
      and at-most-once mailbox delivery;
  (e) Theorem 3 live-PID foreign release guard and Theorem 6 stale-PID reap transition.
-/
theorem witness_four_axis_benchmark_regime :
    (occWriteAdmitted 1 1 100 axis2cSt4 = false ∧ axis2cSt4.global_fence = 3 ∧ axis2cLease1 ≠ axis2cLease2) ∧
    (evalReleaseHealth benchHealthCfg benchLeakSample = .taintedRecovery ∧
     blockedWaiters .taintedRecovery 8 = 8 ∧
     treeStillTainted.parent_state = .taintedRecovery ∧
     childAdmitted { parent_state := .exclusiveDrain, active_children := 0, fencing_token := 1 } = false) ∧
    (MergeLinearizableInv axis2dMq4 ∧ axis2dMq2.tip ≤ axis2dMq4.tip ∧ axis2dMq4.tip = 4 ∧ axis2dMq4.merged_branches.length = 4) ∧
    (preservedTurnCount axis3BenchmarkTurns = 19 ∧
     activeEventCount axis3BenchmarkTurns = 1 ∧
     totalInjectedBytes false 293 128 axis3BenchmarkTurns = 128) ∧
    (mailboxDeliverAdmitted true true true 10 2 (recordDelivery 10 2 []) = false ∧
     mailboxBatchCount 1 = 1 ∧ mailboxBatchCount 10 = 3) ∧
    (externalReleaseAdmitted 2 1 4242 true false 7 7 = false ∧
     externalReleaseAdmitted 2 1 4242 true true 7 7 = true ∧
     leaseReapable 130 50 4242 false = true) := by
  have h_t1_distinct : ∀ t : Nat, ¬ (isLeaseActive axis2cLease1 t ∧ isLeaseActive axis2cLease2 t) := by
    intro t h_both
    have h_eq := (thm1_manifest_mutual_exclusion 100 t axis2cSt2 axis2cLease1 axis2cLease2
      axis2c_reach02 (by simp [allObservedLeases, axis2cSt2])
      (by simp [allObservedLeases, axis2cSt2]) h_both.1 h_both.2).1
    exact (by decide : axis2cLease1 ≠ axis2cLease2) h_eq
  have h_t1_inv := (thm1_manifest_mutual_exclusion 100 60 axis2cSt2 axis2cLease2 axis2cLease2
    axis2c_reach02 (by simp [allObservedLeases, axis2cSt2])
    (by simp [allObservedLeases, axis2cSt2]) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩).2.2
  have h_t2 := thm2_fencing_token_monotonic_invalidation
    axis2cSt2 axis2cSt3 axis2cSt4 1 1 100
    h_t1_inv axis2c_reach23 axis2c_reach34 (by decide)
  have h_t3_deny := thm3_live_pid_release_protection 2 1 4242 7 7 false (by decide) (by decide)
  have h_t3_ok := thm3_live_pid_release_protection 2 1 4242 7 7 true (by decide) (by decide)
  have h_drain_reach : TreeReachable SlotTreeState.init
      { parent_state := .exclusiveDrain, active_children := 0, fencing_token := 1 } :=
    TreeReachable.step (TreeReachable.refl _) (TreeStep.claim_drain SlotTreeState.init rfl)
  have h_t4 := thm4_hierarchical_drain_exclusion
    { parent_state := .exclusiveDrain, active_children := 0, fencing_token := 1 } h_drain_reach
  have _h_tree_reach := tree_tainted_reach
  have _h_t1_disjoint := h_t1_distinct 20
  have h_t5 := thm5_health_gated_tainted_recovery
    benchHealthCfg benchLeakSample 8 treeTainted (Or.inr (Or.inl (by decide)))
  have h_sticky : treeStillTainted.parent_state = .taintedRecovery :=
    Decidable.byContradiction fun h_exit => by
      obtain ⟨_, _, h_eq, _⟩ := h_t5.2.2.2.2.2 rfl (.releaseChild benchHealthCfg benchCleanSample) treeStillTainted tree_sticky_clean_sibling h_exit
      cases h_eq
  have h_t6 := thm6_monotonic_lease_renewal_and_reap
    { owner_cid := 1, holder_pid := 4242, expires_ns := 130, fencing_token := 1 }
    200 2 5000 50 120 false (Or.inr ⟨by decide, rfl⟩) (by decide)
  have h_t7 := thm7_merge_queue_cas_linearizability
    axis2dMq2 axis2dMq4 4 4 false false true axis2d_reach02 axis2d_reach24
  have h_t9 := thm9_mailbox_at_most_once_bounded_wakeup true true true 10 2 1 [] []
  have h_t10 := thm10_zero_gossip_prefix_cache_invariance 293 128
    { unread_asks := 0, has_conflict_notice := false } axis3BenchmarkTurns
  have h_ext_false : externalReleaseAdmitted 2 1 4242 true false 7 7 = false := by
    cases h : externalReleaseAdmitted 2 1 4242 true false 7 7 with
    | false => rfl
    | true => exact absurd (h_t3_deny.mp h).1 (by decide)
  refine ⟨⟨h_t2.2.2.2, rfl, by decide⟩, ⟨h_t5.2.1, h_t5.2.2.2.1, h_sticky, h_t4.2.1 rfl⟩,
          ⟨h_t7.2.1, h_t7.2.2.1, rfl, rfl⟩,
          ⟨by decide, by decide, by rw [h_t10.2.2]; decide⟩,
          ⟨h_t9.1, rfl, rfl⟩,
          ⟨h_ext_false, h_t3_ok.mpr ⟨rfl, by decide, rfl⟩, h_t6.2.1⟩⟩

/--
Witness 2: Delegated CAS Single-Use, Two-Tier Trust Pin Tamper Rejection & Zero-Code AST Scrubbing Witness.
Constructively instantiates Theorems 8, 11a, and 11b:
  (a) Delegated CAS rejects prefix-only CID spoofs (`"cid-child"` != `"cid-child-full"`) and is single-use;
  (b) Tampered repository `.conv_mesh.toml` digest (`1002 != 1001`) is denied Tier B while valid pin admits;
  (c) Two files with distinct proprietary paths, usernames, source code, and function
      identifiers (`proprietary_pricing_engine` vs `public_demo_fn`) satisfy non-circular
      `SameAstTopology` and produce identical `conv-mesh-diag/v1` traces with `0` copied source bytes.
-/
theorem witness_trust_pin_and_scrub_noninterference :
    (let ds : DelegationState :=
      { is_held := true, owner_cid := "cid-parent", delegated_to_cid := some "cid-child-full"
        fencing_token := 3, expires_ns := 500 }
     delegatedTransferAdmitted true true true "cid-child" ds = false ∧
     (applyDelegatedTransfer true true true "cid-child-full" 600 none ds).delegated_to_cid = none) ∧
    tierBExecutionAdmitted 1002 1001 = false ∧
    tierBExecutionAdmitted 1001 1001 = true ∧
    (let f_secret : RawAstFile :=
      { raw_abs_path := "/srv/demo/corp/billing_secret.py"
        raw_username := "acct_alpha"
        raw_source_body := "def proprietary_pricing_engine(x): return x * 42"
        language_ext_id := 1
        line_ending_id := 1
        spans := [{ sym_index := 1, parent_index := 0, raw_identifier := "proprietary_pricing_engine",
                    node_kind := .funcDef, start_line := 1, end_line := 1, nesting_depth := 0 }] }
     let f_public : RawAstFile :=
      { raw_abs_path := "/tmp/demo/public_demo.py"
        raw_username := "acct_beta"
        raw_source_body := "def public_demo_fn(y): return y + 1"
        language_ext_id := 1
        line_ending_id := 1
        spans := [{ sym_index := 1, parent_index := 0, raw_identifier := "public_demo_fn",
                    node_kind := .funcDef, start_line := 1, end_line := 1, nesting_depth := 0 }] }
     scrubFileStrict f_secret = scrubFileStrict f_public ∧
     (scrubFileStrict f_secret).copied_source_bytes = 0) := by
  have h_t8 := thm8_delegated_cas_single_use_and_rollback true true true "cid-child" "cid-child-full" 600
    { is_held := true, owner_cid := "cid-parent", delegated_to_cid := some "cid-child-full"
      fencing_token := 3, expires_ns := 500 }
  have h_t11a := thm11a_two_tier_trust_pin_execution_safety 1002 1001
  refine ⟨⟨h_t8.2.1 (by decide), rfl⟩, h_t11a.2 (Or.inr (by decide)), rfl, ?_⟩
  apply thm11b_zero_code_ast_scrub_noninterference
  exact ⟨rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩⟩

end ConvMeshSpec
