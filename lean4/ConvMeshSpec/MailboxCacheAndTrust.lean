/-
ConvMeshSpec/MailboxCacheAndTrust.lean
======================================
Module 4 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Models:
  - Theorem 9:  At-most-once peer mailbox delivery (persistent under arbitrary
                subsequent deliveries) & bounded wakeup (`<= 3`).
  - Theorem 10: Multi-turn KV-cache prefix invariance & trace-level zero-gossip
                byte accounting under `GOSSIP_INJECTION=0`.
  - Theorem 11a: Two-tier SHA-256 trust-pin execution boundary (Tier A vs. Tier B).
  - Theorem 11b: Non-circular Goguen-Meseguer non-interference for zero-code
                 structural AST scrubbing (`conv-mesh-diag/v1` strict mode).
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
(1) After `(msg_id, recipient_cid)` is recorded in `ledger`, ANY future delivery
    attempt—even after arbitrary subsequent deliveries `suffix` are prepended—
    returns `false` (persistent at-most-once unread semantics).
(2) Any closed, non-target, or expired ask returns `false`.
(3) Per-hook batch size satisfies `mailboxBatchCount unread <= 3` and
    `mailboxBatchCount unread <= unread`.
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

/-- Single agent tool-call turn event for KV-cache prefix invariance accounting. -/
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

/-- A turn preserves the LLM prompt KV-cache prefix iff 0 dynamic hook bytes are injected. -/
def isQuietTurn (ev : TurnEvent) : Bool :=
  decide (ev.unread_asks = 0) && !ev.has_conflict_notice

/-- Count of quiet (prefix-preserved) turns across an arbitrary turn trace. -/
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
Theorem 10: Multi-Turn Zero-Gossip KV-Cache Prefix Invariance & Byte Conservation.
When `gossip_injection = false`:
(1) Every quiet turn (`unread_asks = 0`, `has_conflict_notice = false`) injects
    exactly `0` dynamic hook bytes into the agent context.
(2) Across any multi-turn trajectory `turns` of length `T = turns.length` with
    `U = activeEventCount turns` active unread/conflict events, the exact
    conservation law `preservedTurnCount turns + U = T` holds.
(3) Total injected hook bytes over the full trajectory equal exactly
    `activeEventCount turns * notice_bytes`, independent of `gossip_bytes` and
    independent of sibling peer count (in particular, `0` when all turns are quiet).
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
Executable Tier-B capabilities (`verify_commands`, custom Python providers,
storage/transport overrides) are admitted if and only if the user pinned a
non-zero SHA-256 digest matching the repository's `.conv_mesh.toml`. Any
unpinned (`pinned_sha256 = 0`) or tampered (`repo_toml_sha256 != pinned_sha256`)
repository is strictly denied (`false`).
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
For any two source files `f1` and `f2` sharing the same raw structural AST geometry
(`SameAstTopology f1 f2`, defined directly over raw AST fields without referencing
`scrubSpanStrict`), regardless of arbitrary proprietary `raw_abs_path`, `raw_username`,
`raw_source_body`, and per-symbol `raw_identifier` strings:
(1) `scrubFileStrict f1 = scrubFileStrict f2` (zero information flow from secrets);
(2) `copied_source_bytes = 0` unconditionally.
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

end ConvMeshSpec
