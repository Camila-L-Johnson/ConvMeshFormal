/-
ConvMeshSpec/AxiomCheck.lean
============================
Fail-closed module-provenance Lean 4 kernel audit covering EVERY constant
(theorems, lemmas, definitions, inductives, constructors, recursors, private
helpers, and local declarations) owned by `ConvMeshSpec` across all 6 domain
modules and the current root module.

Elaboration FAILS with a hard error if:
  1. `auditedDecls` contains any duplicate entry, missing declaration, or entry
     that is not an owned `.thmInfo` inside `ConvMeshSpec.*`.
  2. ANY constant in `ConvMeshSpec.*` or in the current root module (including
     inside `ConvMeshSpec.AxiomAudit` or `_aux_*` namespaces) is `.axiomInfo`
     or `.opaqueInfo`.
  3. ANY theorem, lemma, private helper, definition, inductive, constructor, or
     recursor depends on any foundation outside `{propext, Classical.choice, Quot.sound}`.
     Only root-module `.defnInfo` helpers in `ConvMeshSpec.AxiomAudit` or `_aux_*`
     are exempted as harness helpers; `.thmInfo`, `.axiomInfo`, `.opaqueInfo`,
     `.inductInfo`, `.ctorInfo`, and `.recInfo` are NEVER exempted.
  4. ANY primary `thm*` / `prop*` / `witness_*` theorem—including private shadow
     theorems reusing a public name—is omitted from `auditedDecls` (checked on
     the exact raw `Name`, not merely `privateToUserName`).
-/

import Lean
import ConvMeshSpec

open Lean Elab Command

namespace ConvMeshSpec.AxiomAudit

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def auditedDecls : List Name :=
  [ -- Module 1: FencingAndOCC.lean
    `ConvMeshSpec.thm1_manifest_mutual_exclusion,
    `ConvMeshSpec.thm2_fencing_token_monotonic_invalidation,
    `ConvMeshSpec.thm2b_in_tx_occ_and_fenced_manifest_release,
    `ConvMeshSpec.thm3_live_pid_release_protection,
    -- Module 2: HierarchicalSlotsAndHealth.lean
    `ConvMeshSpec.thm4_hierarchical_drain_exclusion,
    `ConvMeshSpec.thm5_health_gated_tainted_recovery,
    `ConvMeshSpec.thm5b_batch_eviction_preserves_parent_taint,
    `ConvMeshSpec.thm5c_multichild_taint_set_clear_completeness,
    `ConvMeshSpec.thm6_monotonic_lease_renewal_and_reap,
    `ConvMeshSpec.thm6b_hierarchical_wait_queue_bounded_drain_liveness,
    -- Module 3: MergeQueueAndDelegation.lean
    `ConvMeshSpec.thm7_merge_queue_cas_linearizability,
    `ConvMeshSpec.thm8_delegated_cas_single_use_and_rollback,
    -- Module 4: NatsRefinement.lean
    `ConvMeshSpec.thm12_nats_multikey_cas_refines_atomic_tree,
    -- Module 5: MailboxCacheAndTrust.lean
    `ConvMeshSpec.thm9_mailbox_at_most_once_bounded_wakeup,
    `ConvMeshSpec.thm9b_concurrent_mailbox_claim_and_sidecar_liveness,
    `ConvMeshSpec.thm10_zero_gossip_prefix_cache_invariance,
    `ConvMeshSpec.thm11a_two_tier_trust_pin_execution_safety,
    `ConvMeshSpec.thm11b_zero_code_ast_scrub_noninterference,
    `ConvMeshSpec.thm11c_bundle_pipeline_noninterference_and_triage_integrity,
    `ConvMeshSpec.thm11d_depth1_forest_and_tierB_precedence,
    -- Module 6: Witnesses.lean
    `ConvMeshSpec.witness_four_axis_benchmark_regime,
    `ConvMeshSpec.witness_trust_pin_and_scrub_noninterference,
    `ConvMeshSpec.witness_a1_a7_hardened_protocol_regime
  ]

private def isPrimaryTheoremName (n : Name) : Bool :=
  let u := Lean.privateToUserName n
  match u with
  | .str _ base =>
    base.startsWith "thm" || base.startsWith "prop" || base.startsWith "witness_"
  | _ => false

private def isOwnedModuleConstant (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some modName =>
      (`ConvMeshSpec).isPrefixOf modName &&
      modName != `ConvMeshSpec.AxiomCheck
    | none => false
  | none => true

private def isAuditHarnessHelper (env : Environment) (name : Name) (cinfo : ConstantInfo) : Bool :=
  match env.getModuleIdxFor? name, cinfo with
  | none, .defnInfo _ =>
    let u := Lean.privateToUserName name
    (`ConvMeshSpec.AxiomAudit).isPrefixOf u || u.toString.startsWith "_aux_"
  | _, _ => false

elab "#verify_standard_axioms" : command => do
  let env ← getEnv
  if auditedDecls.eraseDups.length != auditedDecls.length then
    throwError "AUDIT FAILED: duplicate entry detected in auditedDecls"
  for decl in auditedDecls do
    match env.find? decl with
    | none =>
      throwError "AUDIT FAILED: missing declaration '{decl}'"
    | some cinfo@(.thmInfo _) =>
      if !isOwnedModuleConstant env decl || isAuditHarnessHelper env decl cinfo then
        throwError "AUDIT FAILED: '{decl}' is not an owned ConvMeshSpec theorem"
      let axioms ← liftCoreM (Lean.collectAxioms decl)
      let forbidden := axioms.filter (fun ax => !allowedAxioms.contains ax)
      if !forbidden.isEmpty then
        throwError "AUDIT FAILED: '{decl}' uses non-standard axioms: {forbidden}"
    | some _ =>
      throwError "AUDIT FAILED: audited declaration '{decl}' is not a .thmInfo theorem"
  let mut checkedThmCount : Nat := 0
  let mut checkedDefCount : Nat := 0
  let mut checkedRecCount : Nat := 0
  for (name, cinfo) in env.constants.toList do
    if isOwnedModuleConstant env name then
      match cinfo with
      | .axiomInfo _ =>
        throwError "AUDIT FAILED: custom axiom '{name}' declared inside ConvMeshSpec or root module"
      | .opaqueInfo _ =>
        throwError "AUDIT FAILED: opaque constant '{name}' declared inside ConvMeshSpec or root module"
      | _ => pure ()
      if !isAuditHarnessHelper env name cinfo then
        match cinfo with
        | .thmInfo _ =>
          checkedThmCount := checkedThmCount + 1
          let axioms ← liftCoreM (Lean.collectAxioms name)
          let forbidden := axioms.filter (fun ax => !allowedAxioms.contains ax)
          if !forbidden.isEmpty then
            throwError "AUDIT FAILED: theorem/lemma '{name}' uses non-standard axioms: {forbidden}"
          if isPrimaryTheoremName name && !auditedDecls.contains name then
            throwError "AUDIT FAILED: primary theorem '{name}' is missing from auditedDecls (or is private shadow)"
        | .defnInfo _ =>
          checkedDefCount := checkedDefCount + 1
          let axioms ← liftCoreM (Lean.collectAxioms name)
          let forbidden := axioms.filter (fun ax => !allowedAxioms.contains ax)
          if !forbidden.isEmpty then
            throwError "AUDIT FAILED: definition '{name}' uses non-standard axioms: {forbidden}"
          if isPrimaryTheoremName name then
            throwError "AUDIT FAILED: primary name '{name}' declared as def instead of theorem"
        | .inductInfo _ | .ctorInfo _ =>
          let axioms ← liftCoreM (Lean.collectAxioms name)
          let forbidden := axioms.filter (fun ax => !allowedAxioms.contains ax)
          if !forbidden.isEmpty then
            throwError "AUDIT FAILED: inductive/ctor '{name}' uses non-standard axioms: {forbidden}"
        | .recInfo _ =>
          checkedRecCount := checkedRecCount + 1
          let axioms ← liftCoreM (Lean.collectAxioms name)
          let forbidden := axioms.filter (fun ax => !allowedAxioms.contains ax)
          if !forbidden.isEmpty then
            throwError "AUDIT FAILED: recursor '{name}' uses non-standard axioms: {forbidden}"
        | _ => pure ()
  logInfo m!"AXIOM AUDIT PASSED: {auditedDecls.length}/{auditedDecls.length} primary declarations + {checkedThmCount} elaborated ConvMeshSpec .thmInfo constants + {checkedDefCount} .defnInfo constants + {checkedRecCount} .recInfo constants verified strictly within [propext, Classical.choice, Quot.sound]."

#verify_standard_axioms

end ConvMeshSpec.AxiomAudit
