/-
TraceMonitorMain.lean
=====================
Standalone verified executable entrypoint (`lake exe trace_monitor`) built on top
of `ConvMeshSpec.TraceMonitor` (zero external dependencies, pure total Lean 4).

Usage:
  trace_monitor <trace_file_path>
  trace_monitor -          (reads trace from stdin)
  trace_monitor            (reads trace from stdin)

Wire Format (line-oriented, whitespace-separated tokens, `#` comments and blank lines ignored):
  CFG <max_vram_delta_x100> <min_ram_avail_mb>
  INIT <delta_clk> <r_cas> <t_phys> <global_fence> <current_sha> <tip> <parent> <parent_direct_taint> <child_0> ...
    where <parent> in {clean_free, shared_parent, tainted_recovery, exclusive_drain},
          <parent_direct_taint> in {0, 1, false, true},
          each <child_i> in {clean_free, held:<exp>, pending_taint:<rem>, tainted_recovery}
  INIT_MANIFEST <res_id> <owner_cid> <tok> <acquired_ns> <expires_ns> <file_sha>   (optional, repeatable)
  INIT_MQ <owner_cid> <fencing_token> <acquired_ns> <expires_ns>                    (optional)
  STEP <action_name> <args...>
    Actions:
      advance_phys_clock <dt>
      tick_global_fence
      claim_manifest <res_id> <cid> <clk_owner> <ttl_ns>
      release_manifest <res_id> <cid> <ptok>
      reap_expired_manifest <res_id> <clk_peer>
      acquire_merge_queue <cid> <clk_owner> <ttl_ns>
      release_merge_queue <cid>
      reap_expired_merge_queue <clk_peer>
      coupled_merge_commit <res_id> <cid> <ptok> <observed_base> <new_sha> <clk_owner>
      claim_child <idx> <clk_owner> <ttl_ns>
      release_child <idx> <finite_ok> <vram_delta_x100> <ram_avail_mb> <custom_probe_ok>
      release_child_dirty_stage_pending <idx> <finite_ok> <vram_delta_x100> <ram_avail_mb> <custom_probe_ok>
      release_shared_parent
      reap_child_stage_pending <idx> <clk_peer>
      reconcile_cas_conflict <idx>
      reconcile_pending_child <idx>
      recover_tainted_child <idx> <finite_ok> <vram_delta_x100> <ram_avail_mb> <custom_probe_ok>
      clear_parent_taint <finite_ok> <vram_delta_x100> <ram_avail_mb> <custom_probe_ok>
      admit_exclusive_drain
      release_exclusive_drain <finite_ok> <vram_delta_x100> <ram_avail_mb> <custom_probe_ok>
      release_exclusive_drain_tainted <finite_ok> <vram_delta_x100> <ram_avail_mb> <custom_probe_ok>
  EXPECT_STATE <t_phys> <global_fence> <current_sha> <tip> <parent> <parent_direct_taint>
    (optional post-step assertion checking observed runtime fields against the verified post-state)

Output JSON (stdout, single line):
  Valid:   {"ok": true, "checked_steps": N, "all_states_safe": true, "failed_step": null}
  Invalid: {"ok": false, "checked_steps": K, "all_states_safe": false, "failed_step": idx, "reason": "..."}
-/

import ConvMeshSpec.TraceMonitor

open ConvMeshSpec

private def parseBoolTok (s : String) : Option Bool :=
  match s with
  | "1" | "true" | "True" => some true
  | "0" | "false" | "False" => some false
  | _ => none

private def parseParentMode (s : String) : Option ParentMode :=
  match s with
  | "clean_free" => some .clean_free
  | "shared_parent" => some .shared_parent
  | "tainted_recovery" => some .tainted_recovery
  | "exclusive_drain" => some .exclusive_drain
  | _ => none

private def parseChildMode (s : String) : Option ChildMode :=
  match s with
  | "clean_free" => some .clean_free
  | "tainted_recovery" => some .tainted_recovery
  | _ =>
    match s.splitOn ":" with
    | ["held", nStr] => nStr.toNat?.map ChildMode.held
    | ["pending_taint", nStr] => nStr.toNat?.map ChildMode.pending_taint
    | _ => none

private def parseChildren : List String → Option (List ChildMode)
  | [] => some []
  | tok :: rest =>
    match parseChildMode tok, parseChildren rest with
    | some c, some cs => some (c :: cs)
    | _, _ => none

private def parseSample (fTok vTok rTok cTok : String) : Option HealthSample :=
  match parseBoolTok fTok, vTok.toNat?, rTok.toNat?, parseBoolTok cTok with
  | some fin, some vr, some ram, some cust =>
      some { finite_ok := fin, vram_delta_x100 := vr, ram_avail_mb := ram, custom_probe_ok := cust }
  | _, _, _, _ => none

private def parseAction (toks : List String) : Option ProductAction :=
  match toks with
  | ["advance_phys_clock", dt] =>
      dt.toNat?.map ProductAction.advancePhysClock
  | ["tick_global_fence"] =>
      some .tickGlobalFence
  | ["claim_manifest", rid, cid, clk, ttl] =>
      match rid.toNat?, cid.toNat?, clk.toNat?, ttl.toNat? with
      | some a, some b, some c, some d => some (.claimManifest a b c d)
      | _, _, _, _ => none
  | ["release_manifest", rid, cid, ptok] =>
      match rid.toNat?, cid.toNat?, ptok.toNat? with
      | some a, some b, some c => some (.releaseManifest a b c)
      | _, _, _ => none
  | ["reap_expired_manifest", rid, clk] =>
      match rid.toNat?, clk.toNat? with
      | some a, some b => some (.reapExpiredManifest a b)
      | _, _ => none
  | ["acquire_merge_queue", cid, clk, ttl] =>
      match cid.toNat?, clk.toNat?, ttl.toNat? with
      | some a, some b, some c => some (.acquireMergeQueue a b c)
      | _, _, _ => none
  | ["release_merge_queue", cid] =>
      cid.toNat?.map ProductAction.releaseMergeQueue
  | ["reap_expired_merge_queue", clk] =>
      clk.toNat?.map ProductAction.reapExpiredMergeQueue
  | ["coupled_merge_commit", rid, cid, ptok, obase, nsha, clk] =>
      match rid.toNat?, cid.toNat?, ptok.toNat?, obase.toNat?, nsha.toNat?, clk.toNat? with
      | some a, some b, some c, some d, some e, some f => some (.coupledMergeCommit a b c d e f)
      | _, _, _, _, _, _ => none
  | ["claim_child", idx, clk, ttl] =>
      match idx.toNat?, clk.toNat?, ttl.toNat? with
      | some a, some b, some c => some (.claimChild a b c)
      | _, _, _ => none
  | ["release_child", idx, f, v, r, cu] =>
      match idx.toNat?, parseSample f v r cu with
      | some i, some smp => some (.releaseChild i smp)
      | _, _ => none
  | ["release_child_dirty_stage_pending", idx, f, v, r, cu] =>
      match idx.toNat?, parseSample f v r cu with
      | some i, some smp => some (.releaseChildDirtyStagePending i smp)
      | _, _ => none
  | ["release_shared_parent"] =>
      some .releaseSharedParent
  | ["reap_child_stage_pending", idx, clk] =>
      match idx.toNat?, clk.toNat? with
      | some i, some c => some (.reapChildStagePending i c)
      | _, _ => none
  | ["reconcile_cas_conflict", idx] =>
      idx.toNat?.map ProductAction.reconcileCasConflict
  | ["reconcile_pending_child", idx] =>
      idx.toNat?.map ProductAction.reconcilePendingChild
  | ["recover_tainted_child", idx, f, v, r, cu] =>
      match idx.toNat?, parseSample f v r cu with
      | some i, some smp => some (.recoverTaintedChild i smp)
      | _, _ => none
  | ["clear_parent_taint", f, v, r, cu] =>
      (parseSample f v r cu).map ProductAction.clearParentTaint
  | ["admit_exclusive_drain"] =>
      some .admitExclusiveDrain
  | ["release_exclusive_drain", f, v, r, cu] =>
      (parseSample f v r cu).map ProductAction.releaseExclusiveDrain
  | ["release_exclusive_drain_tainted", f, v, r, cu] =>
      (parseSample f v r cu).map ProductAction.releaseExclusiveDrainTainted
  | _ => none

private def tokenizeLine (line : String) : List String :=
  (line.replace "\t" " ").splitOn " " |>.filter (fun t => !t.isEmpty)

private structure ParsedTrace where
  cfg : HealthThresholds
  initState : ProductState
  hasInit : Bool
  items : List (Sum ProductAction (Nat × Nat × Nat × Nat × ParentMode × Bool))

private def defaultCfg : HealthThresholds :=
  { max_vram_delta_x100 := 500, min_ram_avail_mb := 2048 }

private def defaultInitState : ProductState :=
  { delta_clk := 500
    r_cas := 2
    t_phys := 0
    global_fence := 0
    current_sha := 1
    manifests := []
    retired_leases := []
    merge_queue_owner := none
    tip := 0
    commits := []
    parent := .clean_free
    parent_direct_taint := false
    children := [] }

private def parseLines (acc : ParsedTrace) : List String → Except String ParsedTrace
  | [] => .ok acc
  | rawLine :: rest =>
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      parseLines acc rest
    else
      match tokenizeLine line with
      | [] => parseLines acc rest
      | "CFG" :: mv :: mr :: [] =>
        match mv.toNat?, mr.toNat? with
        | some v, some r => parseLines { acc with cfg := { max_vram_delta_x100 := v, min_ram_avail_mb := r } } rest
        | _, _ => .error "INVALID_CFG"
      | "INIT" :: dclk :: rcas :: tp :: gf :: sha :: tip :: par :: pdt :: childrenToks =>
        match dclk.toNat?, rcas.toNat?, tp.toNat?, gf.toNat?, sha.toNat?, tip.toNat?,
              parseParentMode par, parseBoolTok pdt, parseChildren childrenToks with
        | some d, some rc, some t, some g, some sh, some tpv, some pm, some dtb, some chs =>
          let st0 : ProductState := {
            delta_clk := d, r_cas := rc, t_phys := t, global_fence := g, current_sha := sh,
            manifests := [], retired_leases := [], merge_queue_owner := none,
            tip := tpv, commits := [], parent := pm, parent_direct_taint := dtb, children := chs
          }
          parseLines { acc with initState := st0, hasInit := true } rest
        | _, _, _, _, _, _, _, _, _ => .error "INVALID_INIT"
      | "INIT_MANIFEST" :: rid :: cid :: tok :: acq :: exp :: sha :: [] =>
        match rid.toNat?, cid.toNat?, tok.toNat?, acq.toNat?, exp.toNat?, sha.toNat? with
        | some r, some c, some tk, some aq, some ex, some sh =>
          let l : ActiveManifestLease := {
            owner_cid := c, tok := tk, acquired_ns := aq, expires_ns := ex, file_sha := sh
          }
          let st0 := { acc.initState with manifests := acc.initState.manifests ++ [(r, l)] }
          parseLines { acc with initState := st0 } rest
        | _, _, _, _, _, _ => .error "INVALID_INIT_MANIFEST"
      | "INIT_MQ" :: cid :: ft :: acq :: exp :: [] =>
        match cid.toNat?, ft.toNat?, acq.toNat?, exp.toNat? with
        | some c, some f, some aq, some ex =>
          let mq : MergeQueueLease := {
            owner_cid := c, fencing_token := f, acquired_ns := aq, expires_ns := ex
          }
          let st0 := { acc.initState with merge_queue_owner := some mq }
          parseLines { acc with initState := st0 } rest
        | _, _, _, _ => .error "INVALID_INIT_MQ"
      | "STEP" :: actionToks =>
        match parseAction actionToks with
        | some act => parseLines { acc with items := acc.items ++ [Sum.inl act] } rest
        | none => .error "INVALID_STEP_ACTION"
      | "EXPECT_STATE" :: tp :: gf :: sha :: tip :: par :: pdt :: [] =>
        match tp.toNat?, gf.toNat?, sha.toNat?, tip.toNat?, parseParentMode par, parseBoolTok pdt with
        | some t, some g, some sh, some tpv, some pm, some dtb =>
          parseLines { acc with items := acc.items ++ [Sum.inr (t, g, sh, tpv, pm, dtb)] } rest
        | _, _, _, _, _, _ => .error "INVALID_EXPECT_STATE"
      | _ => .error "UNKNOWN_DIRECTIVE"

private structure MonitorOutcome where
  ok : Bool
  checkedSteps : Nat
  allStatesSafe : Bool
  failedStep : Option Nat
  reason : Option String

private def runTraceItems
    (cfg : HealthThresholds) (cur : ProductState) (stepIdx : Nat)
    (builtRev : List (ProductAction × ProductState)) :
    List (Sum ProductAction (Nat × Nat × Nat × Nat × ParentMode × Bool)) →
    Except (Nat × String) (Nat × List (ProductAction × ProductState))
  | [] => .ok (stepIdx, builtRev.reverse)
  | Sum.inl act :: rest =>
    match execProductAction cfg cur act with
    | none => .error (stepIdx, "STEP_GUARD_VIOLATION")
    | some nxt =>
      if checkProductStep cfg cur act nxt && checkProductInv nxt then
        runTraceItems cfg nxt (stepIdx + 1) ((act, nxt) :: builtRev) rest
      else
        .error (stepIdx, "POST_STATE_INVARIANT_VIOLATION")
  | Sum.inr (tp, gf, sha, tip, pm, pdt) :: rest =>
    if cur.t_phys == tp && cur.global_fence == gf && cur.current_sha == sha &&
       cur.tip == tip && cur.parent == pm && cur.parent_direct_taint == pdt then
      runTraceItems cfg cur stepIdx builtRev rest
    else
      let failIdx := if stepIdx > 0 then stepIdx - 1 else 0
      .error (failIdx, "STATE_MISMATCH")

private def verifyTraceText (text : String) : MonitorOutcome :=
  let initAcc : ParsedTrace := {
    cfg := defaultCfg, initState := defaultInitState, hasInit := false, items := []
  }
  match parseLines initAcc (text.splitOn "\n") with
  | .error msg =>
    { ok := false, checkedSteps := 0, allStatesSafe := false, failedStep := some 0, reason := some msg }
  | .ok parsed =>
    if !parsed.hasInit then
      { ok := false, checkedSteps := 0, allStatesSafe := false, failedStep := some 0, reason := some "MISSING_INIT" }
    else if !checkProductInv parsed.initState then
      { ok := false, checkedSteps := 0, allStatesSafe := false, failedStep := some 0, reason := some "INIT_INVARIANT_VIOLATION" }
    else
      match runTraceItems parsed.cfg parsed.initState 0 [] parsed.items with
      | .error (idx, msg) =>
        { ok := false, checkedSteps := idx, allStatesSafe := false, failedStep := some idx, reason := some msg }
      | .ok (count, traceList) =>
        if checkProductTrace parsed.cfg parsed.initState traceList then
          { ok := true, checkedSteps := count, allStatesSafe := true, failedStep := none, reason := none }
        else
          { ok := false, checkedSteps := count, allStatesSafe := false, failedStep := some count, reason := some "TRACE_CHECK_FAILED" }

private def readStdinBounded : Nat → IO.FS.Stream → String → IO String
  | 0, _, acc => pure acc
  | fuel + 1, stream, acc => do
    let line ← stream.getLine
    if line.isEmpty then
      pure acc
    else
      readStdinBounded fuel stream (acc ++ line)

private def formatOutcomeJson (o : MonitorOutcome) : String :=
  let okStr := if o.ok then "true" else "false"
  let safeStr := if o.allStatesSafe then "true" else "false"
  match o.failedStep, o.reason with
  | none, none =>
      s!"\{\"ok\": {okStr}, \"checked_steps\": {o.checkedSteps}, \"all_states_safe\": {safeStr}, \"failed_step\": null}"
  | some idx, some rsn =>
      s!"\{\"ok\": {okStr}, \"checked_steps\": {o.checkedSteps}, \"all_states_safe\": {safeStr}, \"failed_step\": {idx}, \"reason\": \"{rsn}\"}"
  | some idx, none =>
      s!"\{\"ok\": {okStr}, \"checked_steps\": {o.checkedSteps}, \"all_states_safe\": {safeStr}, \"failed_step\": {idx}}"
  | none, some rsn =>
      s!"\{\"ok\": {okStr}, \"checked_steps\": {o.checkedSteps}, \"all_states_safe\": {safeStr}, \"failed_step\": null, \"reason\": \"{rsn}\"}"

def main (args : List String) : IO UInt32 := do
  let text ←
    match args with
    | [] | ["-"] =>
      let stdin ← IO.getStdin
      readStdinBounded 1000000 stdin ""
    | [path] =>
      IO.FS.readFile path
    | _ =>
      let out : MonitorOutcome := {
        ok := false, checkedSteps := 0, allStatesSafe := false,
        failedStep := some 0, reason := some "USAGE_ERROR"
      }
      IO.println (formatOutcomeJson out)
      return 2
  let res := verifyTraceText text
  IO.println (formatOutcomeJson res)
  return if res.ok then 0 else 1
