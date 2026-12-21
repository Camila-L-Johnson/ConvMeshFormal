/-
ConvMeshSpec/MailboxCacheAndTrust.lean
======================================
Module 5 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Models:
  - Theorem 9:   At-most-once peer mailbox delivery & bounded wakeup (`<= 3`).
  - Theorem 9b:  Transactional mailbox claim serialization & sidecar liveness.
  - Theorem 10:  Zero-mutation quiet-turn hook byte accounting & prefix preservation.
  - Theorem 10b: Prompt-state LCP prefix preservation & append-only unread-once tail bound.
  - Theorem 11a: Two-tier SHA-256 trust-pin execution boundary (Tier A vs. Tier B).
  - Theorem 11b: Non-circular Goguen-Meseguer non-interference for zero-code AST scrubbing.
  - Theorem 11c: Diagnostic bundle pipeline non-interference & triage integrity.
  - Theorem 11d: Depth-1 hierarchy forest soundness & Tier-B trust precedence.
  - Theorem 11e: Delimited-release outline factorization & `selfAuditPrivacy` soundness.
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

/-- Structured prompt state separating a mutable system prefix from append-only conversation turns. -/
structure PromptState where
  system_prefix : List Nat
  turns : List (List Nat)
  deriving DecidableEq, Repr

/-- Flattened token/byte sequence seen by an LLM prefix KV-cache. -/
def PromptState.flatten (ps : PromptState) : List Nat :=
  ps.system_prefix ++ ps.turns.flatten

/-- Exact length of the longest common prefix of two token/byte streams. -/
def longestCommonPrefixLen : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => if x = y then 1 + longestCommonPrefixLen xs ys else 0

/-- Append one turn body (with optional append-only hook tail) without mutating `system_prefix`. -/
def appendTurnTail (ps : PromptState) (turn_body hook_tail : List Nat) : PromptState :=
  { ps with turns := ps.turns ++ [turn_body ++ hook_tail] }

/-- Count of system-prefix mutations across a boolean trace indicating unread-banner presence. -/
def prefixInvalidations : Bool → List Bool → Nat
  | _, [] => 0
  | prev, cur :: rest =>
    (if prev != cur then 1 else 0) + prefixInvalidations cur rest

/-- Count of turns where a transient unread-ask banner is active. -/
def unreadBannerTurns : List Bool → Nat
  | [] => 0
  | cur :: rest => (if cur then 1 else 0) + unreadBannerTurns rest

/-- Unread-once deduplication of ask IDs emitted on a single turn against `ledger`. -/
def dedupDeliverTurn (ledger : List Nat) : List Nat → List Nat × List Nat
  | [] => ([], ledger)
  | id :: rest =>
    if ledger.contains id then
      dedupDeliverTurn ledger rest
    else
      let r := dedupDeliverTurn (id :: ledger) rest
      (id :: r.1, r.2)

/-- Total unread-once ask deliveries across an arbitrary multi-turn sequence of ask batches. -/
def totalUnreadOnceDeliveries (ledger : List Nat) : List (List Nat) → Nat
  | [] => 0
  | batch :: rest =>
    let r := dedupDeliverTurn ledger batch
    r.1.length + totalUnreadOnceDeliveries r.2 rest

/-- Total append-only tail hook bytes injected across turns (at most `per_ask_bytes` per unique ask). -/
def totalAppendOnlyTailBytes (per_ask_bytes : Nat) (ledger : List Nat) : List (List Nat) → Nat
  | [] => 0
  | batch :: rest =>
    let r := dedupDeliverTurn ledger batch
    r.1.length * per_ask_bytes + totalAppendOnlyTailBytes per_ask_bytes r.2 rest

private def unseenAskCount (ledger : List Nat) : List Nat → Nat
  | [] => 0
  | hd :: tl => (if ledger.contains hd then 0 else 1) + unseenAskCount ledger tl

private theorem lcp_append_left (p suf : List Nat) :
    longestCommonPrefixLen p (p ++ suf) = p.length := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    simp [longestCommonPrefixLen, ih]; omega

private theorem prompt_flatten_append_turn (ps : PromptState) (t : List Nat) :
    ({ ps with turns := ps.turns ++ [t] } : PromptState).flatten = ps.flatten ++ t := by
  unfold PromptState.flatten
  simp [List.flatten_append, List.append_assoc]

private theorem prefixInvalidations_bound :
    ∀ (prev : Bool) (flags : List Bool),
      prefixInvalidations prev flags ≤ 2 * unreadBannerTurns flags + (if prev then 1 else 0) := by
  intro prev flags
  induction flags generalizing prev with
  | nil =>
    cases prev <;> simp [prefixInvalidations, unreadBannerTurns]
  | cons cur rest ih =>
    have hrest := ih cur
    cases prev <;> cases cur <;> simp [prefixInvalidations, unreadBannerTurns] at hrest ⊢ <;> omega

private theorem unseenAskCount_cons_le (ask_univ ledger : List Nat) (x : Nat) :
    unseenAskCount (x :: ledger) ask_univ ≤ unseenAskCount ledger ask_univ := by
  induction ask_univ with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    unfold unseenAskCount
    rw [List.contains_cons]
    cases ledger.contains hd <;> cases (hd == x) <;> simp <;> omega

private theorem unseenAskCount_cons_lt (ask_univ ledger : List Nat) (x : Nat)
    (h_mem : x ∈ ask_univ) (h_new : ledger.contains x = false) :
    unseenAskCount (x :: ledger) ask_univ + 1 ≤ unseenAskCount ledger ask_univ := by
  induction ask_univ with
  | nil => cases h_mem
  | cons hd tl ih =>
    cases h_mem with
    | head =>
      have hle := unseenAskCount_cons_le tl ledger x
      unfold unseenAskCount
      rw [List.contains_cons, h_new]
      simp
      omega
    | tail _ htl =>
      have hsub := ih htl
      unfold unseenAskCount
      rw [List.contains_cons]
      cases ledger.contains hd <;> cases (hd == x) <;> simp <;> omega

private theorem dedupDeliverTurn_bound (ask_univ ledger batch : List Nat)
    (h_sub : ∀ x ∈ batch, x ∈ ask_univ) :
    (dedupDeliverTurn ledger batch).1.length + unseenAskCount (dedupDeliverTurn ledger batch).2 ask_univ ≤
      unseenAskCount ledger ask_univ := by
  induction batch generalizing ledger with
  | nil => simp [dedupDeliverTurn]
  | cons hd tl ih =>
    have h_hd_in : hd ∈ ask_univ := h_sub hd List.mem_cons_self
    have h_tl_in : ∀ x ∈ tl, x ∈ ask_univ := fun x hx => h_sub x (List.mem_cons_of_mem hd hx)
    unfold dedupDeliverTurn
    cases h_c : ledger.contains hd with
    | true =>
      simp only [↓reduceIte]
      exact ih ledger h_tl_in
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have h1 := ih (hd :: ledger) h_tl_in
      have h2 := unseenAskCount_cons_lt ask_univ ledger hd h_hd_in h_c
      omega

private theorem totalUnreadOnceDeliveries_le_unseen (ask_univ ledger : List Nat) (batches : List (List Nat))
    (h_sub : ∀ b ∈ batches, ∀ x ∈ b, x ∈ ask_univ) :
    totalUnreadOnceDeliveries ledger batches ≤ unseenAskCount ledger ask_univ := by
  induction batches generalizing ledger with
  | nil => simp [totalUnreadOnceDeliveries]
  | cons hd tl ih =>
    unfold totalUnreadOnceDeliveries
    dsimp only
    have h1 := dedupDeliverTurn_bound ask_univ ledger hd (h_sub hd List.mem_cons_self)
    have h2 := ih (dedupDeliverTurn ledger hd).2 (fun b hb => h_sub b (List.mem_cons_of_mem hd hb))
    omega

private theorem totalAppendOnlyTailBytes_eq (per_ask_bytes : Nat) (ledger : List Nat) (batches : List (List Nat)) :
    totalAppendOnlyTailBytes per_ask_bytes ledger batches =
      totalUnreadOnceDeliveries ledger batches * per_ask_bytes := by
  induction batches generalizing ledger with
  | nil => simp [totalAppendOnlyTailBytes, totalUnreadOnceDeliveries]
  | cons hd tl ih =>
    unfold totalAppendOnlyTailBytes totalUnreadOnceDeliveries
    dsimp only
    rw [ih]
    exact (Nat.add_mul _ _ _).symm

/--
Theorem 10b (Prompt-State LCP Preservation & Append-Only Unread-Once Tail Bound):
1. Under mutable system-prefix injection: any quiet turn (`hook_tail = []`) preserves 100% of
   the prior flattened prompt prefix (`longestCommonPrefixLen prev.flatten next.flatten = prev.flatten.length`),
   and `U = unreadBannerTurns flags` transient unread ask turns cause at most `2 * U` prefix
   invalidations (insertion + removal), strictly below `T = flags.length` under per-turn gossip
   whenever `2 * U < T`.
2. Under append-only tail injection: every turn preserves 100% prefix match, quiet turns inject
   `0` hook bytes, and unread-once deduplication over a finite universe `unique_asks` bounds total
   injected tail bytes across arbitrary `T` turns by `3 * unique_asks.length * b_max` (independent of `T`)
   whenever each unique ask injects at most `3 * b_max` bytes (e.g., bounded ask/wakeup/answer notices).
-/
theorem thm10b_prefix_cache_and_tail_bound
    (ps : PromptState) (turn_body hook_tail : List Nat)
    (flags : List Bool)
    (unique_asks : List Nat) (batches : List (List Nat))
    (per_ask_bytes b_max : Nat)
    (h_sub : ∀ b ∈ batches, ∀ x ∈ b, x ∈ unique_asks)
    (h_per_ask : per_ask_bytes ≤ 3 * b_max) :
    (longestCommonPrefixLen ps.flatten (appendTurnTail ps turn_body []).flatten = ps.flatten.length) ∧
    (prefixInvalidations false flags ≤ 2 * unreadBannerTurns flags) ∧
    (2 * unreadBannerTurns flags < flags.length → prefixInvalidations false flags < flags.length) ∧
    (longestCommonPrefixLen ps.flatten (appendTurnTail ps turn_body hook_tail).flatten = ps.flatten.length) ∧
    (totalAppendOnlyTailBytes per_ask_bytes [] [[]] = 0) ∧
    (totalAppendOnlyTailBytes per_ask_bytes [] batches ≤ 3 * unique_asks.length * b_max) := by
  have h_lcp_quiet :
      longestCommonPrefixLen ps.flatten (appendTurnTail ps turn_body []).flatten = ps.flatten.length := by
    unfold appendTurnTail
    rw [prompt_flatten_append_turn]
    exact lcp_append_left ps.flatten (turn_body ++ [])
  have h_lcp_tail :
      longestCommonPrefixLen ps.flatten (appendTurnTail ps turn_body hook_tail).flatten = ps.flatten.length := by
    unfold appendTurnTail
    rw [prompt_flatten_append_turn]
    exact lcp_append_left ps.flatten (turn_body ++ hook_tail)
  have h_inv_2u : prefixInvalidations false flags ≤ 2 * unreadBannerTurns flags := by
    have hb := prefixInvalidations_bound false flags
    simpa using hb
  have h_init : ∀ xs : List Nat, unseenAskCount [] xs = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ tl ih =>
      simp [unseenAskCount, ih]
      omega
  have h_deliv_le : totalUnreadOnceDeliveries [] batches ≤ unique_asks.length := by
    have hu := totalUnreadOnceDeliveries_le_unseen unique_asks [] batches h_sub
    have h0 := h_init unique_asks
    omega
  refine ⟨h_lcp_quiet, h_inv_2u, fun hlt => by omega, h_lcp_tail,
    by simp [totalAppendOnlyTailBytes, dedupDeliverTurn], ?_⟩
  rw [totalAppendOnlyTailBytes_eq]
  have h1 : totalUnreadOnceDeliveries [] batches * per_ask_bytes ≤
      unique_asks.length * (3 * b_max) := Nat.mul_le_mul h_deliv_le h_per_ask
  have h2 : unique_asks.length * (3 * b_max) = 3 * unique_asks.length * b_max := by
    rw [← Nat.mul_assoc, Nat.mul_comm unique_asks.length 3]
  omega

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

/-- Language-agnostic AST node classification enum aligned with runtime `conv-mesh-diag/v1`. -/
inductive AstNodeKind where
  | funcDef
  | asyncFuncDef
  | classDef
  | braceDecl
  | unknown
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

/-- Intermediate pure-structural AST outline released prior to zero-code rendering. -/
structure ScrubbedOutline where
  language_ext_id : Nat
  line_ending_id : Nat
  span_outline : List ScrubbedAstSpan
  deriving DecidableEq, Repr

/-- Pure numeric/enum projection of a single raw AST span (drops `raw_identifier`). -/
def scrubSpanStrict (sp : RawAstSpan) : ScrubbedAstSpan :=
  { sym_index := sp.sym_index
    parent_index := sp.parent_index
    node_kind := sp.node_kind
    start_line := sp.start_line
    end_line := sp.end_line
    nesting_depth := sp.nesting_depth }

/-- Extract the delimited-release structural outline (language, EOL, numeric span geometry only). -/
def extractOutline (f : RawAstFile) : ScrubbedOutline :=
  { language_ext_id := f.language_ext_id
    line_ending_id := f.line_ending_id
    span_outline := f.spans.map scrubSpanStrict }

/-- Render a structural outline into a zero-code `ScrubbedAstTrace` (`copied_source_bytes = 0`). -/
def renderOutline (o : ScrubbedOutline) : ScrubbedAstTrace :=
  { language_ext_id := o.language_ext_id
    line_ending_id := o.line_ending_id
    copied_source_bytes := 0
    spans := o.span_outline }

/-- Strict zero-code diagnostic projection (`conv-mesh-diag/v1`) factored through `extractOutline`. -/
def scrubFileStrict (f : RawAstFile) : ScrubbedAstTrace :=
  renderOutline (extractOutline f)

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
  · unfold scrubFileStrict renderOutline extractOutline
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

/-- Pure total character-prefix predicate for substring privacy auditing. -/
def listHasPrefix : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => decide (a = b) && listHasPrefix as bs

/-- Pure total contiguous-substring predicate over character lists. -/
def listHasSubstr : List Char → List Char → Bool
  | [], needle => needle.isEmpty
  | h :: hs, needle => listHasPrefix (h :: hs) needle || listHasSubstr hs needle

/-- True iff non-empty raw secret token `needle` occurs as a contiguous substring of `haystack`. -/
def secretOccursIn (needle haystack : String) : Bool :=
  !needle.isEmpty && listHasSubstr haystack.toList needle.toList

/-- Emitted string fields carried by a scrubbed diagnostic bundle. -/
def emittedBundleStrings (sb : ScrubbedDiagBundle) : List String :=
  [sb.scrubbed_exc_name]

/-- Raw secret tokens extracted from a diagnostic bundle (paths, usernames, source, raw identifiers). -/
def secretTokensOf (b : RawDiagBundle) : List String :=
  b.ast_file.raw_abs_path ::
  b.ast_file.raw_username ::
  b.ast_file.raw_source_body ::
  b.ast_file.spans.map RawAstSpan.raw_identifier

/-- Computable pre-export privacy self-audit verifying `copied_source_bytes = 0` and zero secret occurrences. -/
def selfAuditPrivacy (secrets : List String) (sb : ScrubbedDiagBundle) : Bool :=
  decide (sb.ast_trace.copied_source_bytes = 0) &&
  (emittedBundleStrings sb).all (fun field =>
    secrets.all (fun tok => !secretOccursIn tok field))

private theorem listHasPrefix_self (cs : List Char) : listHasPrefix cs cs = true := by
  induction cs with
  | nil => rfl
  | cons hd tl ih => simp [listHasPrefix, ih]

private theorem listHasSubstr_self (cs : List Char) : listHasSubstr cs cs = true := by
  cases cs with
  | nil => rfl
  | cons hd tl => simp [listHasSubstr, listHasPrefix_self]

private theorem secretOccursIn_self (s : String) (h_ne : s.isEmpty = false) :
    secretOccursIn s s = true := by
  unfold secretOccursIn
  simp [h_ne, listHasSubstr_self]

private theorem sameGeometry_of_scrubSpans_eq (xs ys : List RawAstSpan)
    (h_eq : xs.map scrubSpanStrict = ys.map scrubSpanStrict) :
    SameRawSpansGeometry xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => trivial
    | cons _ _ => simp at h_eq
  | cons x xt ih =>
    cases ys with
    | nil => simp at h_eq
    | cons y yt =>
      simp only [List.map_cons, List.cons.injEq] at h_eq
      rcases h_eq with ⟨h_hd, h_tl⟩
      unfold scrubSpanStrict at h_hd
      injection h_hd with h1 h2 h3 h4 h5 h6
      exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, ih yt h_tl⟩

private theorem sameAstTopology_iff_extractOutline_eq (f1 f2 : RawAstFile) :
    SameAstTopology f1 f2 ↔ extractOutline f1 = extractOutline f2 := by
  constructor
  · intro h_topo
    rcases h_topo with ⟨h1, h2, h3⟩
    unfold extractOutline
    rw [h1, h2, scrubSpans_eq_of_sameGeometry f1.spans f2.spans h3]
  · intro h_eq
    unfold extractOutline at h_eq
    injection h_eq with h1 h2 h3
    exact ⟨h1, h2, sameGeometry_of_scrubSpans_eq f1.spans f2.spans h3⟩

/--
Theorem 11e (Delimited-Release Outline Factorization & `selfAuditPrivacy` Soundness):
1. `scrubFileStrict` factors explicitly through `extractOutline` and `renderOutline`, and
   low-security equivalence `SameAstTopology f1 f2` holds iff `extractOutline f1 = extractOutline f2`.
2. `selfAuditPrivacy secrets sb = true` holds iff `sb.ast_trace.copied_source_bytes = 0` and
   every secret token in `secrets` has zero substring occurrence in every emitted string field.
3. For any non-allowlisted bundle `b` whose raw secrets do not occur inside `"ExternalException"`,
   `selfAuditPrivacy (secretTokensOf b) (scrubBundleStrict b) = true` guarantees zero secret leakage.
4. Any leaky bundle directly emitting a non-empty secret token `tok ∈ secrets` is rejected
   (`selfAuditPrivacy secrets sb = false`).
-/
theorem thm11e_delimited_release_and_self_audit_sound
    (f f1 f2 : RawAstFile)
    (secrets : List String) (sb : ScrubbedDiagBundle) (b : RawDiagBundle) :
    (scrubFileStrict f = renderOutline (extractOutline f)) ∧
    (SameAstTopology f1 f2 ↔ extractOutline f1 = extractOutline f2) ∧
    (selfAuditPrivacy secrets sb = true ↔
      (sb.ast_trace.copied_source_bytes = 0 ∧
        ∀ field ∈ emittedBundleStrings sb, ∀ tok ∈ secrets, secretOccursIn tok field = false)) ∧
    (b.exc_allowlisted = false →
      (∀ tok ∈ secretTokensOf b, secretOccursIn tok "ExternalException" = false) →
      selfAuditPrivacy (secretTokensOf b) (scrubBundleStrict b) = true ∧
      ∀ field ∈ emittedBundleStrings (scrubBundleStrict b),
        ∀ tok ∈ secretTokensOf b, secretOccursIn tok field = false) ∧
    (∀ tok ∈ secrets, tok.isEmpty = false → sb.scrubbed_exc_name = tok →
      selfAuditPrivacy secrets sb = false) := by
  have h_iff :
      selfAuditPrivacy secrets sb = true ↔
        (sb.ast_trace.copied_source_bytes = 0 ∧
          ∀ field ∈ emittedBundleStrings sb, ∀ tok ∈ secrets, secretOccursIn tok field = false) := by
    unfold selfAuditPrivacy
    simp [Bool.and_eq_true, List.all_eq_true]
  refine ⟨rfl, sameAstTopology_iff_extractOutline_eq f1 f2, h_iff, ?_, ?_⟩
  · intro h_not_al h_disj
    have h_zero : (scrubBundleStrict b).ast_trace.copied_source_bytes = 0 := rfl
    have h_no_leak :
        ∀ field ∈ emittedBundleStrings (scrubBundleStrict b),
          ∀ tok ∈ secretTokensOf b, secretOccursIn tok field = false := by
      intro field hf tok htok
      unfold emittedBundleStrings scrubBundleStrict at hf
      simp [h_not_al] at hf
      subst hf
      exact h_disj tok htok
    exact ⟨by
      unfold selfAuditPrivacy
      simp [List.all_eq_true, h_zero]
      exact h_no_leak, h_no_leak⟩
  · intro tok htok h_ne h_eq
    cases h_aud : selfAuditPrivacy secrets sb with
    | false => rfl
    | true =>
      have h_sound := (h_iff.mp h_aud).2 sb.scrubbed_exc_name (by simp [emittedBundleStrings]) tok htok
      rw [h_eq, secretOccursIn_self tok h_ne] at h_sound
      cases h_sound

end ConvMeshSpec
