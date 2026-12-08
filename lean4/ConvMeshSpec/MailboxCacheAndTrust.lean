/-
ConvMeshSpec/MailboxCacheAndTrust.lean
======================================
Module 5 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Models:
  - Theorem 9:   At-most-once peer mailbox delivery & bounded wakeup (`<= 3`).
  - Theorem 9b:  Transactional mailbox claim serialization & sidecar liveness.
  - Theorem 10:  Zero-mutation quiet-turn hook byte accounting & prefix preservation.
  - Theorem 11a: Two-tier SHA-256 trust-pin execution boundary (Tier A vs. Tier B).
  - Theorem 11b: Non-circular Goguen-Meseguer non-interference for zero-code AST scrubbing.
  - Theorem 11c: Diagnostic bundle pipeline non-interference & triage integrity.
  - Theorem 11d: Depth-1 hierarchy forest soundness & Tier-B trust precedence.
-/

namespace ConvMeshSpec

/-- Mailbox delivery ledger tracking `(msg_id, recipient_cid)` pairs already injected. -/
abbrev DeliveryLedger := List (Nat × Nat)

/-- Unread-once mailbox wakeup admission predicate (`mailbox.py`). -/
def mailboxDeliverAdmitted
    (is_open is_target not_expired : Bool)
    (msg_id recipient_cid : Nat)
    (ledger : DeliveryLedger) : Bool :=
  is_open && is_target && not_expired && !(ledger.contains (msg_id, recipient_cid))

/-- Recording a delivery inserts `(msg_id, recipient_cid)` into `mesh_mailbox_deliveries`. -/
def recordDelivery (msg_id recipient_cid : Nat) (ledger : DeliveryLedger) : DeliveryLedger :=
  (msg_id, recipient_cid) :: ledger

/-- Bounded per-hook wakeup batch cap (at most 3 unread ask summaries per tool call). -/
def mailboxBatchCount (unread_count : Nat) : Nat :=
  min unread_count 3

private theorem contains_append_recorded
    (x : Nat × Nat) (suffix ledger : DeliveryLedger) :
    (suffix ++ (x :: ledger)).contains x = true := by
  induction suffix with
  | nil => simp
  | cons hd tl ih =>
    rw [List.cons_append, List.contains_cons, ih, Bool.or_true]

/--
Theorem 9: At-Most-Once Peer Mailbox Delivery & Bounded Wakeup Batch.
After `(msg_id, recipient_cid)` is recorded in `ledger`, any future delivery attempt
returns `false` even after arbitrary subsequent deliveries `suffix`; closed, non-target,
or expired asks return `false`; and batch size satisfies `mailboxBatchCount <= min(unread, 3)`.
-/
theorem thm9_mailbox_at_most_once_bounded_wakeup
    (is_open is_target not_expired : Bool)
    (msg_id recipient_cid unread_count : Nat)
    (ledger suffix : DeliveryLedger) :
    mailboxDeliverAdmitted is_open is_target not_expired msg_id recipient_cid
      (suffix ++ recordDelivery msg_id recipient_cid ledger) = false ∧
    ((is_open = false ∨ is_target = false ∨ not_expired = false) →
      mailboxDeliverAdmitted is_open is_target not_expired msg_id recipient_cid ledger = false) ∧
    (mailboxBatchCount unread_count ≤ 3 ∧ mailboxBatchCount unread_count ≤ unread_count) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mailboxDeliverAdmitted recordDelivery
    rw [contains_append_recorded (msg_id, recipient_cid) suffix ledger]
    simp
  · intro h_fail
    unfold mailboxDeliverAdmitted
    rcases h_fail with h_o | h_t | h_e
    · rw [h_o]; simp
    · rw [h_t]; simp
    · rw [h_e]; simp
  · unfold mailboxBatchCount
    exact ⟨Nat.min_le_right unread_count 3, Nat.min_le_left unread_count 3⟩

/-- Transactional `INSERT OR IGNORE` mailbox claim returning `(rowcount_eq_1, next_ledger)`. -/
def claimMailboxTx
    (committed : Bool) (key : Nat × Nat) (ledger : DeliveryLedger) :
    Bool × DeliveryLedger :=
  if committed && !(ledger.contains key) then
    (true, key :: ledger)
  else
    (false, ledger)

/-- Sidecar hint-file retention rule: unlink only after committed transaction with zero open asks. -/
def postCommitSidecar (committed : Bool) (rem_open : Nat) (sidecar : Bool) : Bool :=
  if committed && decide (rem_open = 0) then
    false
  else
    sidecar

/--
Theorem 9b: Concurrent Mailbox Claim Serialization & Post-Commit Sidecar Liveness.
Two sequentialized concurrent claims on the same canonical `(msg_id, recipient_cid)`
key satisfy `!(emit1 && emit2)`, uncommitted claims emit `false` without mutating
`ledger`, and `0 < rem_open` preserves an active wakeup sidecar (`sidecar = true`).
-/
theorem thm9b_concurrent_mailbox_claim_and_sidecar_liveness
    (committed1 committed2 committed sidecar : Bool)
    (key : Nat × Nat) (rem_open : Nat) (ledger : DeliveryLedger) :
    (let r1 := claimMailboxTx committed1 key ledger
     let r2 := claimMailboxTx committed2 key r1.2
     !(r1.1 && r2.1) = true) ∧
    claimMailboxTx false key ledger = (false, ledger) ∧
    (0 < rem_open → sidecar = true →
      postCommitSidecar committed rem_open sidecar = true) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    unfold claimMailboxTx
    cases (committed1 && !(ledger.contains key)) <;> simp
  · unfold claimMailboxTx
    simp
  · intro h_pos h_sc
    unfold postCommitSidecar
    have h_nz : decide (rem_open = 0) = false := decide_eq_false (by omega)
    simp [h_nz, h_sc]

/-- Single agent tool-call turn event for zero-mutation quiet-turn byte accounting. -/
structure TurnEvent where
  unread_asks : Nat
  has_conflict_notice : Bool
  deriving DecidableEq, Repr

/-- Dynamic hook context bytes injected on a single turn when `gossip_injection = false`. -/
def turnInjectedBytes (gossip_injection : Bool) (gossip_bytes notice_bytes : Nat) (ev : TurnEvent) : Nat :=
  if gossip_injection then
    gossip_bytes
  else if ev.unread_asks = 0 ∧ ev.has_conflict_notice = false then
    0
  else
    notice_bytes

/-- A turn is quiet (zero injected bytes, preserving prior prompt prefix) iff no asks or conflicts fire. -/
def isQuietTurn (ev : TurnEvent) : Bool :=
  decide (ev.unread_asks = 0) && !ev.has_conflict_notice

/-- Count of quiet (zero-injection) turns across an arbitrary turn trace. -/
def preservedTurnCount : List TurnEvent → Nat
  | [] => 0
  | ev :: rest => (if isQuietTurn ev then 1 else 0) + preservedTurnCount rest

/-- Count of active event turns (unread ask arrival or conflict notice) across a trace. -/
def activeEventCount : List TurnEvent → Nat
  | [] => 0
  | ev :: rest => (if isQuietTurn ev then 0 else 1) + activeEventCount rest

/-- Total dynamic hook bytes injected across an entire multi-turn trajectory. -/
def totalInjectedBytes (gossip_injection : Bool) (gossip_bytes notice_bytes : Nat) : List TurnEvent → Nat
  | [] => 0
  | ev :: rest =>
    turnInjectedBytes gossip_injection gossip_bytes notice_bytes ev +
    totalInjectedBytes gossip_injection gossip_bytes notice_bytes rest

/--
Theorem 10: Zero-Mutation Quiet-Turn Hook Byte Accounting & Prefix Preservation.
When `gossip_injection = false` and hooks do not mutate prior turns: every quiet turn
injects `0` dynamic hook bytes, `preservedTurnCount + activeEventCount = turns.length`,
and total injected bytes equal `activeEventCount turns * notice_bytes` independent of `gossip_bytes`.
-/
theorem thm10_zero_gossip_prefix_cache_invariance
    (gossip_bytes notice_bytes : Nat)
    (ev : TurnEvent)
    (turns : List TurnEvent) :
    (isQuietTurn ev = true → turnInjectedBytes false gossip_bytes notice_bytes ev = 0) ∧
    preservedTurnCount turns + activeEventCount turns = turns.length ∧
    totalInjectedBytes false gossip_bytes notice_bytes turns = activeEventCount turns * notice_bytes := by
  refine ⟨?_, ?_, ?_⟩
  · intro h_q
    unfold isQuietTurn at h_q
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h_q
    unfold turnInjectedBytes
    simp [h_q.1, h_q.2]
  · induction turns with
    | nil => rfl
    | cons hd tl ih =>
      unfold preservedTurnCount activeEventCount
      cases hq : isQuietTurn hd <;> simp [List.length] <;> omega
  · induction turns with
    | nil =>
      simp [totalInjectedBytes, activeEventCount]
    | cons hd tl ih =>
      unfold totalInjectedBytes activeEventCount
      cases hq : isQuietTurn hd with
      | true =>
        have h_q := hq
        unfold isQuietTurn at h_q
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h_q
        have h_zero : turnInjectedBytes false gossip_bytes notice_bytes hd = 0 := by
          unfold turnInjectedBytes
          simp [h_q.1, h_q.2]
        rw [h_zero, ih]
        simp
      | false =>
        have h_nq : ¬ (hd.unread_asks = 0 ∧ hd.has_conflict_notice = false) := by
          intro h_both
          unfold isQuietTurn at hq
          simp [h_both.1, h_both.2] at hq
        have h_nb : turnInjectedBytes false gossip_bytes notice_bytes hd = notice_bytes := by
          unfold turnInjectedBytes
          simp [h_nq]
        rw [h_nb, ih]
        simp [Nat.add_mul, Nat.add_comm]

/-- Two-tier trust-pin execution gate (`config.py` Tier A vs. Tier B). -/
def tierBExecutionAdmitted (repo_toml_sha256 pinned_sha256 : Nat) : Bool :=
  decide (0 < pinned_sha256) && decide (repo_toml_sha256 = pinned_sha256)

/--
Theorem 11a: Two-Tier SHA-256 Trust-Pin Execution Safety.
Executable Tier-B capabilities are admitted if and only if a non-zero SHA-256 pin
exactly matches `.conv_mesh.toml`; any unpinned (`0`) or tampered digest is denied.
-/
theorem thm11a_two_tier_trust_pin_execution_safety
    (repo_toml_sha256 pinned_sha256 : Nat) :
    (tierBExecutionAdmitted repo_toml_sha256 pinned_sha256 = true ↔
      (0 < pinned_sha256 ∧ repo_toml_sha256 = pinned_sha256)) ∧
    ((pinned_sha256 = 0 ∨ repo_toml_sha256 ≠ pinned_sha256) →
      tierBExecutionAdmitted repo_toml_sha256 pinned_sha256 = false) := by
  constructor
  · unfold tierBExecutionAdmitted
    simp [Bool.and_eq_true, decide_eq_true_eq]
  · intro h_bad
    unfold tierBExecutionAdmitted
    rcases h_bad with h_zero | h_ne
    · subst h_zero
      simp
    · have h_d : decide (repo_toml_sha256 = pinned_sha256) = false := decide_eq_false h_ne
      simp [h_d]

/-- Language-agnostic AST node classification enum (`conv-mesh-diag/v1`). -/
inductive AstNodeKind where
  | funcDef
  | asyncFuncDef
  | classDef
  | rustImpl
  | tsArrow
  | goFunc
  | cppDecl
  deriving DecidableEq, Repr

/-- Raw in-memory AST span containing sensitive proprietary identifiers. -/
structure RawAstSpan where
  sym_index : Nat
  parent_index : Nat
  raw_identifier : String
  node_kind : AstNodeKind
  start_line : Nat
  end_line : Nat
  nesting_depth : Nat
  deriving DecidableEq, Repr

/-- Raw local source file context prior to diagnostic scrubbing. -/
structure RawAstFile where
  raw_abs_path : String
  raw_username : String
  raw_source_body : String
  language_ext_id : Nat
  line_ending_id : Nat
  spans : List RawAstSpan
  deriving DecidableEq, Repr

/-- Scrubbed zero-code AST span record emitted under `conv-mesh-diag/v1 --redact strict`. -/
structure ScrubbedAstSpan where
  sym_index : Nat
  parent_index : Nat
  node_kind : AstNodeKind
  start_line : Nat
  end_line : Nat
  nesting_depth : Nat
  deriving DecidableEq, Repr

/-- Scrubbed zero-code diagnostic AST trace record (`copied_source_bytes = 0`). -/
structure ScrubbedAstTrace where
  language_ext_id : Nat
  line_ending_id : Nat
  copied_source_bytes : Nat
  spans : List ScrubbedAstSpan
  deriving DecidableEq, Repr

/-- Pure numeric/enum projection of a single raw AST span (drops `raw_identifier`). -/
def scrubSpanStrict (sp : RawAstSpan) : ScrubbedAstSpan :=
  { sym_index := sp.sym_index
    parent_index := sp.parent_index
    node_kind := sp.node_kind
    start_line := sp.start_line
    end_line := sp.end_line
    nesting_depth := sp.nesting_depth }

/-- Strict zero-code diagnostic projection (`conv-mesh-diag/v1`). -/
def scrubFileStrict (f : RawAstFile) : ScrubbedAstTrace :=
  { language_ext_id := f.language_ext_id
    line_ending_id := f.line_ending_id
    copied_source_bytes := 0
    spans := f.spans.map scrubSpanStrict }

/-- Non-circular raw geometric equivalence of two raw AST spans (ignores `raw_identifier`). -/
def SameRawSpanGeometry (s1 s2 : RawAstSpan) : Prop :=
  s1.sym_index = s2.sym_index ∧
  s1.parent_index = s2.parent_index ∧
  s1.node_kind = s2.node_kind ∧
  s1.start_line = s2.start_line ∧
  s1.end_line = s2.end_line ∧
  s1.nesting_depth = s2.nesting_depth

/-- Elementwise geometric equivalence across two raw AST span lists (never invokes `scrubSpanStrict`). -/
def SameRawSpansGeometry : List RawAstSpan → List RawAstSpan → Prop
  | [], [] => True
  | s1 :: t1, s2 :: t2 => SameRawSpanGeometry s1 s2 ∧ SameRawSpansGeometry t1 t2
  | _, _ => False

/-- Low-security structural equivalence ignoring all secret strings (paths, users, source code, identifiers). -/
def SameAstTopology (f1 f2 : RawAstFile) : Prop :=
  f1.language_ext_id = f2.language_ext_id ∧
  f1.line_ending_id = f2.line_ending_id ∧
  SameRawSpansGeometry f1.spans f2.spans

private theorem scrubSpans_eq_of_sameGeometry
    (xs ys : List RawAstSpan)
    (h_geom : SameRawSpansGeometry xs ys) :
    xs.map scrubSpanStrict = ys.map scrubSpanStrict := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases h_geom
  | cons x xt ih =>
    cases ys with
    | nil => cases h_geom
    | cons y yt =>
      rcases h_geom with ⟨⟨h1, h2, h3, h4, h5, h6⟩, h_tail⟩
      have h_hd : scrubSpanStrict x = scrubSpanStrict y := by
        unfold scrubSpanStrict
        rw [h1, h2, h3, h4, h5, h6]
      simp [List.map, h_hd, ih yt h_tail]

/--
Theorem 11b: Goguen-Meseguer Non-Interference for Zero-Code Structural AST Scrubbing.
Any two source files sharing raw `SameAstTopology` produce identical `scrubFileStrict`
traces with `copied_source_bytes = 0`, independent of paths, usernames, source, or identifiers.
-/
theorem thm11b_zero_code_ast_scrub_noninterference
    (f1 f2 : RawAstFile)
    (h_topo : SameAstTopology f1 f2) :
    scrubFileStrict f1 = scrubFileStrict f2 ∧
    (scrubFileStrict f1).copied_source_bytes = 0 := by
  rcases h_topo with ⟨h_lang, h_eol, h_spans⟩
  constructor
  · unfold scrubFileStrict
    rw [h_lang, h_eol, scrubSpans_eq_of_sameGeometry f1.spans f2.spans h_spans]
  · rfl

/-- Raw diagnostic bundle combining an AST file, exception metadata, and triage flags. -/
structure RawDiagBundle where
  ast_file : RawAstFile
  exc_allowlisted : Bool
  raw_exc_name : String
  privacy_ok : Bool
  replay_ok : Bool
  provided_fp : Nat
  computed_fp : Nat
  deriving DecidableEq, Repr

/-- Scrubbed zero-code diagnostic bundle output emitted under strict redaction. -/
structure ScrubbedDiagBundle where
  ast_trace : ScrubbedAstTrace
  scrubbed_exc_name : String
  deriving DecidableEq, Repr

/-- Strict bundle scrubber: applies positional AST scrub and allowlists exception names. -/
def scrubBundleStrict (b : RawDiagBundle) : ScrubbedDiagBundle :=
  { ast_trace := scrubFileStrict b.ast_file
    scrubbed_exc_name := if b.exc_allowlisted then b.raw_exc_name else "ExternalException" }

/-- Low-security bundle equivalence ignoring secret source strings and non-allowlisted exception names. -/
def SameBundlePublicShape (b1 b2 : RawDiagBundle) : Prop :=
  SameAstTopology b1.ast_file b2.ast_file ∧
  b1.exc_allowlisted = b2.exc_allowlisted ∧
  (b1.exc_allowlisted = true → b1.raw_exc_name = b2.raw_exc_name)

/-- Triage ingestion gate requiring privacy verification, replay validity, and fingerprint parity. -/
def triageBundleAdmitted (b : RawDiagBundle) : Bool :=
  b.privacy_ok && b.replay_ok && decide (b.provided_fp = b.computed_fp)

/--
Theorem 11c: Diagnostic Bundle Pipeline Non-Interference & Triage Integrity.
Bundles with identical `SameBundlePublicShape` emit identical `scrubBundleStrict` outputs
(mapping non-allowlisted exceptions to `"ExternalException"`), and `triageBundleAdmitted`
holds iff privacy, replay, and fingerprint verification all pass simultaneously.
-/
theorem thm11c_bundle_pipeline_noninterference_and_triage_integrity
    (b1 b2 b : RawDiagBundle) :
    (SameBundlePublicShape b1 b2 → scrubBundleStrict b1 = scrubBundleStrict b2) ∧
    (triageBundleAdmitted b = true ↔
      (b.privacy_ok = true ∧ b.replay_ok = true ∧ b.provided_fp = b.computed_fp)) := by
  constructor
  · intro h_shape
    rcases h_shape with ⟨h_topo, h_al, h_exc⟩
    have h_ast : scrubFileStrict b1.ast_file = scrubFileStrict b2.ast_file :=
      (thm11b_zero_code_ast_scrub_noninterference b1.ast_file b2.ast_file h_topo).1
    unfold scrubBundleStrict
    cases h_flag : b1.exc_allowlisted with
    | true =>
      have h_al2 : b2.exc_allowlisted = true := by rw [← h_al, h_flag]
      have h_nm : b1.raw_exc_name = b2.raw_exc_name := h_exc h_flag
      simp [h_ast, h_al2, h_nm]
    | false =>
      have h_al2 : b2.exc_allowlisted = false := by rw [← h_al, h_flag]
      simp [h_ast, h_al2]
  · unfold triageBundleAdmitted
    simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Directed parent -> child slot hierarchy edge. -/
structure HierarchyEdge where
  parent : Nat
  child : Nat
  deriving DecidableEq, Repr

/-- Pairwise edge validator rejecting depth-2 chains and duplicate-parent children. -/
def edgeConsistentWith (e : HierarchyEdge) : List HierarchyEdge → Bool
  | [] => true
  | e2 :: rest =>
    decide (e.child ≠ e2.parent) &&
    (decide (e.child ≠ e2.child) || decide (e.parent = e2.parent)) &&
    edgeConsistentWith e rest

/-- Checks all edges in `xs` have no self-loops and are pairwise consistent with `all_edges`. -/
def checkDepth1Edges (all_edges : List HierarchyEdge) : List HierarchyEdge → Bool
  | [] => true
  | e :: rest =>
    decide (e.parent ≠ e.child) &&
    edgeConsistentWith e all_edges &&
    checkDepth1Edges all_edges rest

/-- Depth-1 hierarchy forest validator: zero self-loops, zero depth-2 chains, unique parent per child. -/
def isValidDepth1Forest (edges : List HierarchyEdge) : Bool :=
  checkDepth1Edges edges edges

private theorem edgeConsistentWith_sound
    (e : HierarchyEdge) (ys : List HierarchyEdge)
    (h_ok : edgeConsistentWith e ys = true) :
    ∀ e2 ∈ ys, e.child ≠ e2.parent ∧ (e.child = e2.child → e.parent = e2.parent) := by
  induction ys with
  | nil =>
    intro _ h_mem
    cases h_mem
  | cons hd tl ih =>
    unfold edgeConsistentWith at h_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h_ok
    rcases h_ok with ⟨⟨h_nchain, h_uniq⟩, h_tl⟩
    intro e2 h_mem
    cases h_mem with
    | head =>
      refine ⟨h_nchain, ?_⟩
      intro h_ceq
      rcases h_uniq with h_cne | h_peq
      · exact absurd h_ceq h_cne
      · exact h_peq
    | tail _ h_in =>
      exact ih h_tl e2 h_in

private theorem checkDepth1Edges_sound
    (all_edges xs : List HierarchyEdge)
    (h_ok : checkDepth1Edges all_edges xs = true) :
    ∀ e ∈ xs,
      e.parent ≠ e.child ∧
      (∀ e2 ∈ all_edges, e.child ≠ e2.parent ∧ (e.child = e2.child → e.parent = e2.parent)) := by
  induction xs with
  | nil =>
    intro _ h_mem
    cases h_mem
  | cons hd tl ih =>
    unfold checkDepth1Edges at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_ok
    rcases h_ok with ⟨⟨h_nloop, h_cons⟩, h_tl⟩
    intro e h_mem
    cases h_mem with
    | head =>
      exact ⟨h_nloop, edgeConsistentWith_sound hd all_edges h_cons⟩
    | tail _ h_in =>
      exact ih h_tl e h_in

/-- Precedence resolver for Tier-B config fields; untrusted repos always fall back to `default_val`. -/
def resolveTierB (repo_trusted : Bool) (repo_val trust_val default_val : Nat) : Nat :=
  if repo_trusted then
    if trust_val ≠ 0 then trust_val
    else if repo_val ≠ 0 then repo_val
    else default_val
  else
    default_val

/--
Theorem 11d: Depth-1 Slot Hierarchy Forest Soundness & Tier-B Trust Precedence.
Any edge list passing `isValidDepth1Forest` is free of self-loops and depth-2 chains
and assigns every child a unique parent; untrusted repositories (`repo_trusted = false`)
always resolve Tier-B settings to `default_val`.
-/
theorem thm11d_depth1_forest_and_tierB_precedence
    (edges : List HierarchyEdge)
    (repo_val trust_val default_val : Nat) :
    (isValidDepth1Forest edges = true →
      ∀ e ∈ edges,
        e.parent ≠ e.child ∧
        (∀ e2 ∈ edges, e.child ≠ e2.parent ∧ (e.child = e2.child → e.parent = e2.parent))) ∧
    resolveTierB false repo_val trust_val default_val = default_val := by
  constructor
  · intro h_ok
    exact checkDepth1Edges_sound edges edges h_ok
  · unfold resolveTierB
    simp

end ConvMeshSpec
