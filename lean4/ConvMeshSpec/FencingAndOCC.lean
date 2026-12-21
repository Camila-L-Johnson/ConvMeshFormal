/-
ConvMeshSpec/FencingAndOCC.lean
===============================
Module 1 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Models hard-exclusive lockfile leases with bounded TTLs, shared multi-resource
monotonic fencing sequences, SHA-256 optimistic concurrency control (OCC),
in-transaction manifest OCC & fenced release/refresh, multi-step store
reachability with derived interval mutual exclusion, and live-PID release
protection.
-/

namespace ConvMeshSpec

/-- Hard-exclusive manifest/lockfile lease record matching SQLite `file_leases`. -/
structure ManifestLease where
  owner_cid : Nat
  pid : Nat
  fencing_token : Nat
  file_sha256 : Nat
  acquired_ns : Nat
  expires_ns : Nat
  deriving DecidableEq, Repr

/-- Bounded-TTL lease activity predicate at timestamp `t`. -/
def isLeaseActive (l : ManifestLease) (t : Nat) : Prop :=
  l.acquired_ns ≤ t ∧ t < l.expires_ns

/-- Committed manifest write event recorded in the linearizable store log. -/
structure CommitEvent where
  owner_cid : Nat
  fencing_token : Nat
  observed_sha256 : Nat
  new_sha256 : Nat
  deriving DecidableEq, Repr

/-- Store state for a single hard-exclusive manifest resource sharing `global_fence`. -/
structure ManifestStoreState where
  global_fence : Nat
  clock_ns : Nat
  current_sha256 : Nat
  active_lease : Option ManifestLease
  closed_leases : List ManifestLease
  commits : List CommitEvent
  deriving DecidableEq, Repr

/-- Initial clean manifest store state before any lease grants. -/
def ManifestStoreState.init (initial_sha256 : Nat) : ManifestStoreState :=
  { global_fence := 0
    clock_ns := 0
    current_sha256 := initial_sha256
    active_lease := none
    closed_leases := []
    commits := [] }

/-- All active and retired effective lease intervals observed in `st`. -/
def allObservedLeases (st : ManifestStoreState) : List ManifestLease :=
  match st.active_lease with
  | none => st.closed_leases
  | some l => l :: st.closed_leases

/-- Highest fencing token ever granted to this manifest resource (0 before first grant). -/
def resourceFence (st : ManifestStoreState) : Nat :=
  match allObservedLeases st with
  | [] => 0
  | l :: _ => l.fencing_token

/-- Strict chronological/fencing separation across a history of lease intervals. -/
def LeaseHistoryOrdered : List ManifestLease → Prop
  | [] => True
  | l :: rest =>
    (∀ prev ∈ rest, prev.fencing_token < l.fencing_token ∧ prev.expires_ns ≤ l.acquired_ns) ∧
    LeaseHistoryOrdered rest

/-- Fencing + SHA-256 OCC write admission predicate under shared multi-resource `global_fence`. -/
def occWriteAdmitted
    (holder_cid holder_tok expected_sha : Nat)
    (st : ManifestStoreState) : Bool :=
  match st.active_lease with
  | none => false
  | some l =>
    decide (l.owner_cid = holder_cid) &&
    decide (l.fencing_token = holder_tok) &&
    decide (l.fencing_token ≤ st.global_fence) &&
    decide (0 < holder_tok) &&
    decide (st.current_sha256 = expected_sha)

/-- Release admission predicate enforcing owner-CID match and live-PID fencing protection. -/
def externalReleaseAdmitted
    (caller_cid owner_cid caller_pid holder_pid : Nat)
    (pid_alive protect_same_pid force_live_pid : Bool)
    (presented_tok lease_tok : Nat) : Bool :=
  if decide (caller_cid ≠ owner_cid) then
    false
  else
    let pid_protected :=
      decide (holder_pid ≠ 0) && pid_alive &&
      (protect_same_pid || decide (caller_pid ≠ holder_pid))
    if !pid_protected then
      true
    else
      force_live_pid && decide (0 < presented_tok) && decide (presented_tok = lease_tok)

/-- In-transaction SHA-256 OCC guard executed inside `BEGIN IMMEDIATE`. -/
def claimManifestInTx (expected_sha tx_disk_sha : Nat) : Bool :=
  decide (expected_sha = 0) || decide (expected_sha = tx_disk_sha)

/-- Fenced manifest release predicate rejecting mismatched or stale positive tokens. -/
def releaseManifestFenced
    (caller_cid : Nat) (presented_tok : Option Nat) (l : ManifestLease) : Bool :=
  decide (caller_cid = l.owner_cid) &&
  match presented_tok with
  | none => true
  | some t => decide (t = 0) || decide (t = l.fencing_token)

/-- Monotonic expiry refresh preserving at least the existing manifest lease deadline. -/
def refreshManifestExpiry (l : ManifestLease) (new_exp : Nat) : ManifestLease :=
  { l with expires_ns := max new_exp l.expires_ns }

/-- Protocol actions on the hard-exclusive manifest store. -/
inductive ManifestAction where
  | grantFresh (owner_cid pid now_ns ttl_ns : Nat)
  | reapAndGrant (owner_cid pid now_ns ttl_ns : Nat) (holder_pid_alive : Bool)
  | renewSameOwner (caller_cid now_ns new_exp_ns : Nat)
  | commitWrite (caller_cid tok expected_sha new_sha : Nat)
  | releaseLease (caller_cid caller_pid now_ns : Nat)
      (pid_alive protect_same_pid force_live : Bool) (presented_tok : Nat)
  | tickGlobalFence
  deriving DecidableEq, Repr

/-- Small-step operational semantics of SQLite WAL `BEGIN IMMEDIATE` manifest transitions. -/
inductive ManifestStep : ManifestStoreState → ManifestAction → ManifestStoreState → Prop where
  | grant_fresh (st : ManifestStoreState) (cid pid now_ns ttl_ns : Nat)
      (h_free : st.active_lease = none)
      (h_clk : st.clock_ns ≤ now_ns)
      (h_ttl : 0 < ttl_ns) :
      ManifestStep st (.grantFresh cid pid now_ns ttl_ns)
        { st with
          global_fence := st.global_fence + 1
          clock_ns := now_ns
          active_lease := some
            { owner_cid := cid
              pid := pid
              fencing_token := st.global_fence + 1
              file_sha256 := st.current_sha256
              acquired_ns := now_ns
              expires_ns := now_ns + ttl_ns } }
  | reap_and_grant (st : ManifestStoreState) (l : ManifestLease)
      (cid pid now_ns ttl_ns : Nat) (holder_pid_alive : Bool)
      (h_held : st.active_lease = some l)
      (h_clk : st.clock_ns ≤ now_ns)
      (h_reapable : l.expires_ns ≤ now_ns ∨ (l.pid ≠ 0 ∧ holder_pid_alive = false))
      (h_ttl : 0 < ttl_ns) :
      ManifestStep st (.reapAndGrant cid pid now_ns ttl_ns holder_pid_alive)
        { st with
          global_fence := st.global_fence + 1
          clock_ns := now_ns
          active_lease := some
            { owner_cid := cid
              pid := pid
              fencing_token := st.global_fence + 1
              file_sha256 := st.current_sha256
              acquired_ns := now_ns
              expires_ns := now_ns + ttl_ns }
          closed_leases := { l with expires_ns := min l.expires_ns now_ns } :: st.closed_leases }
  | renew_same (st : ManifestStoreState) (l : ManifestLease) (cid now_ns new_exp_ns : Nat)
      (h_held : st.active_lease = some l)
      (h_owner : l.owner_cid = cid)
      (h_clk : st.clock_ns ≤ now_ns) :
      ManifestStep st (.renewSameOwner cid now_ns new_exp_ns)
        { st with
          clock_ns := now_ns
          active_lease := some { l with expires_ns := max new_exp_ns l.expires_ns } }
  | commit_write (st : ManifestStoreState) (cid tok expected_sha new_sha : Nat)
      (h_ok : occWriteAdmitted cid tok expected_sha st = true) :
      ManifestStep st (.commitWrite cid tok expected_sha new_sha)
        { st with
          current_sha256 := new_sha
          commits :=
            { owner_cid := cid
              fencing_token := tok
              observed_sha256 := expected_sha
              new_sha256 := new_sha } :: st.commits }
  | release_lease (st : ManifestStoreState) (l : ManifestLease)
      (cid caller_pid now_ns : Nat)
      (pid_alive protect_same_pid force_live : Bool) (presented_tok : Nat)
      (h_held : st.active_lease = some l)
      (h_clk : st.clock_ns ≤ now_ns)
      (h_ok : externalReleaseAdmitted cid l.owner_cid caller_pid l.pid
        pid_alive protect_same_pid force_live presented_tok l.fencing_token = true) :
      ManifestStep st (.releaseLease cid caller_pid now_ns pid_alive protect_same_pid force_live presented_tok)
        { st with
          clock_ns := now_ns
          active_lease := none
          closed_leases := { l with expires_ns := min l.expires_ns now_ns } :: st.closed_leases }
  | tick_global_fence (st : ManifestStoreState) :
      ManifestStep st .tickGlobalFence
        { st with global_fence := st.global_fence + 1 }

/-- Multi-step reachability over finite manifest store executions. -/
inductive ManifestReachable : ManifestStoreState → ManifestStoreState → Prop where
  | refl (st : ManifestStoreState) : ManifestReachable st st
  | step {s1 s2 s3 : ManifestStoreState} {a : ManifestAction}
      (h_reach : ManifestReachable s1 s2)
      (h_step : ManifestStep s2 a s3) :
      ManifestReachable s1 s3

/-- Store consistency invariant linking active leases, retired history, and commits to `global_fence` and `clock_ns`. -/
def StoreFenceInv (st : ManifestStoreState) : Prop :=
  (∀ l, st.active_lease = some l →
    0 < l.fencing_token ∧ l.fencing_token ≤ st.global_fence ∧
    l.acquired_ns < l.expires_ns ∧ l.acquired_ns ≤ st.clock_ns) ∧
  (∀ c ∈ st.closed_leases,
    0 < c.fencing_token ∧ c.fencing_token ≤ st.global_fence ∧ c.expires_ns ≤ st.clock_ns) ∧
  LeaseHistoryOrdered (allObservedLeases st) ∧
  (∀ c ∈ st.commits, 0 < c.fencing_token ∧ c.fencing_token ≤ st.global_fence)

private theorem storeFenceInv_init (sha0 : Nat) :
    StoreFenceInv (ManifestStoreState.init sha0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l h; simp [ManifestStoreState.init] at h
  · intro c h; simp [ManifestStoreState.init] at h
  · simp [ManifestStoreState.init, allObservedLeases, LeaseHistoryOrdered]
  · intro c h; simp [ManifestStoreState.init] at h

private theorem resourceFence_le_global {st : ManifestStoreState}
    (h_inv : StoreFenceInv st) :
    resourceFence st ≤ st.global_fence := by
  rcases h_inv with ⟨h_lease, h_closed, _, _⟩
  unfold resourceFence allObservedLeases
  cases h_al : st.active_lease with
  | some l => exact (h_lease l h_al).2.1
  | none =>
    cases h_cl : st.closed_leases with
    | nil => exact Nat.zero_le _
    | cons c rest =>
      have hc : c ∈ st.closed_leases := by rw [h_cl]; exact List.Mem.head rest
      exact (h_closed c hc).2.1

private theorem leaseHistoryOrdered_disjoint_active
    {ls : List ManifestLease}
    (h_ord : LeaseHistoryOrdered ls)
    {l1 l2 : ManifestLease} {t : Nat}
    (h1 : l1 ∈ ls) (h2 : l2 ∈ ls)
    (ha1 : isLeaseActive l1 t) (ha2 : isLeaseActive l2 t) :
    l1 = l2 := by
  induction ls with
  | nil => cases h1
  | cons hd tl ih =>
    rcases h_ord with ⟨h_hd, h_tl⟩
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ h2_tl =>
        exfalso
        have h_sep := (h_hd l2 h2_tl).2
        rcases ha1 with ⟨h1_lo, _⟩
        rcases ha2 with ⟨_, h2_hi⟩
        omega
    | tail _ h1_tl =>
      cases h2 with
      | head =>
        exfalso
        have h_sep := (h_hd l1 h1_tl).2
        rcases ha1 with ⟨_, h1_hi⟩
        rcases ha2 with ⟨h2_lo, _⟩
        omega
      | tail _ h2_tl =>
        exact ih h_tl h1_tl h2_tl

private theorem storeFenceInv_step {s1 s2 : ManifestStoreState} {a : ManifestAction}
    (h_inv : StoreFenceInv s1) (h_step : ManifestStep s1 a s2) :
    StoreFenceInv s2 ∧
    s1.global_fence ≤ s2.global_fence ∧
    resourceFence s1 ≤ resourceFence s2 ∧
    s1.clock_ns ≤ s2.clock_ns := by
  have h_rf_le : resourceFence s1 ≤ s1.global_fence := resourceFence_le_global h_inv
  rcases h_inv with ⟨h_lease, h_closed, h_ord, h_comm⟩
  cases h_step with
  | grant_fresh _ _ now_ns ttl_ns h_free h_clk h_ttl =>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by dsimp; omega, by show resourceFence s1 ≤ s1.global_fence + 1; omega, h_clk⟩
    · intro l hl
      simp only [Option.some.injEq] at hl
      subst hl
      exact ⟨by dsimp; omega, Nat.le_refl _, by dsimp; omega, Nat.le_refl _⟩
    · intro c hc
      have h_prev := h_closed c hc
      exact ⟨h_prev.1, by dsimp; omega, Nat.le_trans h_prev.2.2 h_clk⟩
    · unfold allObservedLeases at h_ord ⊢
      rw [h_free] at h_ord
      refine ⟨?_, h_ord⟩
      intro prev hp
      have h_prev := h_closed prev hp
      exact ⟨by dsimp; omega, Nat.le_trans h_prev.2.2 h_clk⟩
    · intro c hc
      have h_prev := h_comm c hc
      exact ⟨h_prev.1, by dsimp; omega⟩
  | reap_and_grant l0 _ _ now_ns ttl_ns _ h_held h_clk _ h_ttl =>
    have hl0 := h_lease l0 h_held
    unfold allObservedLeases at h_ord
    rw [h_held] at h_ord
    rcases h_ord with ⟨h_l0_prev, h_closed_ord⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by dsimp; omega, by show resourceFence s1 ≤ s1.global_fence + 1; omega, h_clk⟩
    · intro l hl
      simp only [Option.some.injEq] at hl
      subst hl
      exact ⟨by dsimp; omega, Nat.le_refl _, by dsimp; omega, Nat.le_refl _⟩
    · intro c hc
      cases hc with
      | head =>
        exact ⟨hl0.1, by dsimp; omega, Nat.min_le_right l0.expires_ns now_ns⟩
      | tail _ hc_tl =>
        have h_prev := h_closed c hc_tl
        exact ⟨h_prev.1, by dsimp; omega, Nat.le_trans h_prev.2.2 h_clk⟩
    · unfold allObservedLeases
      refine ⟨?_, ⟨?_, h_closed_ord⟩⟩
      · intro prev hp
        cases hp with
        | head =>
          exact ⟨by dsimp; omega, Nat.min_le_right l0.expires_ns now_ns⟩
        | tail _ hp_tl =>
          have h_prev := h_closed prev hp_tl
          exact ⟨by dsimp; omega, Nat.le_trans h_prev.2.2 h_clk⟩
      · intro prev hp
        exact h_l0_prev prev hp
    · intro c hc
      have h_prev := h_comm c hc
      exact ⟨h_prev.1, by dsimp; omega⟩
  | renew_same l0 _ now_ns new_exp h_held _ h_clk =>
    have hl0 := h_lease l0 h_held
    unfold allObservedLeases at h_ord
    rw [h_held] at h_ord
    rcases h_ord with ⟨h_l0_prev, h_closed_ord⟩
    have h_rf_same : resourceFence s1 ≤
        resourceFence { s1 with clock_ns := now_ns, active_lease := some { l0 with expires_ns := max new_exp l0.expires_ns } } := by
      unfold resourceFence allObservedLeases
      rw [h_held]
      exact Nat.le_refl _
    refine ⟨⟨?_, ?_, ?_, h_comm⟩, Nat.le_refl _, h_rf_same, h_clk⟩
    · intro l hl
      simp only [Option.some.injEq] at hl
      subst hl
      exact ⟨hl0.1, hl0.2.1, Nat.lt_of_lt_of_le hl0.2.2.1 (Nat.le_max_right new_exp l0.expires_ns), Nat.le_trans hl0.2.2.2 h_clk⟩
    · intro c hc
      have h_prev := h_closed c hc
      exact ⟨h_prev.1, h_prev.2.1, Nat.le_trans h_prev.2.2 h_clk⟩
    · unfold allObservedLeases
      exact ⟨h_l0_prev, h_closed_ord⟩
  | commit_write _ _ _ _ h_ok =>
    refine ⟨⟨h_lease, h_closed, h_ord, ?_⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    intro c hc
    cases hc with
    | head =>
      unfold occWriteAdmitted at h_ok
      cases h_al : s1.active_lease with
      | none => simp [h_al] at h_ok
      | some l =>
        simp [h_al] at h_ok
        rcases h_ok with ⟨⟨⟨⟨_, h_tok⟩, h_gf⟩, h_pos⟩, _⟩
        exact ⟨h_pos, by dsimp; omega⟩
    | tail _ h_in =>
      exact h_comm c h_in
  | release_lease l0 _ _ now_ns _ _ _ _ h_held h_clk _ =>
    have hl0 := h_lease l0 h_held
    unfold allObservedLeases at h_ord
    rw [h_held] at h_ord
    rcases h_ord with ⟨h_l0_prev, h_closed_ord⟩
    have h_rf_same : resourceFence s1 ≤
        resourceFence { s1 with clock_ns := now_ns, active_lease := none, closed_leases := { l0 with expires_ns := min l0.expires_ns now_ns } :: s1.closed_leases } := by
      unfold resourceFence allObservedLeases
      rw [h_held]
      exact Nat.le_refl _
    refine ⟨⟨?_, ?_, ?_, h_comm⟩, Nat.le_refl _, h_rf_same, h_clk⟩
    · intro l hl; simp at hl
    · intro c hc
      cases hc with
      | head =>
        exact ⟨hl0.1, hl0.2.1, Nat.min_le_right l0.expires_ns now_ns⟩
      | tail _ hc_tl =>
        have h_prev := h_closed c hc_tl
        exact ⟨h_prev.1, h_prev.2.1, Nat.le_trans h_prev.2.2 h_clk⟩
    · unfold allObservedLeases
      exact ⟨h_l0_prev, h_closed_ord⟩
  | tick_global_fence =>
    refine ⟨⟨?_, ?_, h_ord, ?_⟩, by dsimp; omega, Nat.le_refl _, Nat.le_refl _⟩
    · intro l hl
      have h_prev := h_lease l hl
      exact ⟨h_prev.1, by dsimp; omega, h_prev.2.2.1, h_prev.2.2.2⟩
    · intro c hc
      have h_prev := h_closed c hc
      exact ⟨h_prev.1, by dsimp; omega, h_prev.2.2⟩
    · intro c hc
      have h_prev := h_comm c hc
      exact ⟨h_prev.1, by dsimp; omega⟩

private theorem storeReachable_mono {s0 s : ManifestStoreState}
    (h_inv0 : StoreFenceInv s0) (h_reach : ManifestReachable s0 s) :
    StoreFenceInv s ∧
    s0.global_fence ≤ s.global_fence ∧
    resourceFence s0 ≤ resourceFence s ∧
    s0.clock_ns ≤ s.clock_ns := by
  induction h_reach with
  | refl => exact ⟨h_inv0, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | step _ h_step ih =>
    have hs := storeFenceInv_step ih.1 h_step
    exact ⟨hs.1, Nat.le_trans ih.2.1 hs.2.1, Nat.le_trans ih.2.2.1 hs.2.2.1, Nat.le_trans ih.2.2.2 hs.2.2.2⟩

/--
Theorem 1: Hard-Exclusive Manifest Mutual Exclusion & Multi-Step Store Soundness.
Derived directly from `ManifestReachable (ManifestStoreState.init sha0) st`
with zero external non-overlap hypotheses: any two observed leases active at
timestamp `t` are identical (`l1 = l2`), and `StoreFenceInv st` holds inductively.
-/
theorem thm1_manifest_mutual_exclusion
    (sha0 t : Nat) (st : ManifestStoreState)
    (l1 l2 : ManifestLease)
    (h_reach : ManifestReachable (ManifestStoreState.init sha0) st)
    (h_in1 : l1 ∈ allObservedLeases st)
    (h_in2 : l2 ∈ allObservedLeases st)
    (h_act1 : isLeaseActive l1 t)
    (h_act2 : isLeaseActive l2 t) :
    l1 = l2 ∧ l1.owner_cid = l2.owner_cid ∧ StoreFenceInv st := by
  have h_inv : StoreFenceInv st := (storeReachable_mono (storeFenceInv_init sha0) h_reach).1
  have h_eq : l1 = l2 := leaseHistoryOrdered_disjoint_active h_inv.2.2.1 h_in1 h_in2 h_act1 h_act2
  exact ⟨h_eq, congrArg ManifestLease.owner_cid h_eq, h_inv⟩

/--
Theorem 2: Monotonic Fencing Token Invalidation Across Arbitrary Reachable Traces.
Along any reachable trace `s0 ->* s ->* s'` (including sibling `tickGlobalFence` steps),
both `global_fence` and `resourceFence` advance monotonically, and once `resourceFence s`
exceeds `stale_tok`, every subsequent state `s'` permanently rejects `stale_tok`.
-/
theorem thm2_fencing_token_monotonic_invalidation
    (s0 s s' : ManifestStoreState)
    (holder_cid stale_tok expected_sha : Nat)
    (h_inv0 : StoreFenceInv s0)
    (h_reach1 : ManifestReachable s0 s)
    (h_reach2 : ManifestReachable s s')
    (h_stale : stale_tok < resourceFence s) :
    s0.global_fence ≤ s.global_fence ∧
    s.global_fence ≤ s'.global_fence ∧
    resourceFence s0 ≤ resourceFence s ∧
    resourceFence s ≤ resourceFence s' ∧
    stale_tok < resourceFence s' ∧
    occWriteAdmitted holder_cid stale_tok expected_sha s' = false := by
  have hm1 := storeReachable_mono h_inv0 h_reach1
  have hm2 := storeReachable_mono hm1.1 h_reach2
  have h_lt : stale_tok < resourceFence s' := Nat.lt_of_lt_of_le h_stale hm2.2.2.1
  refine ⟨hm1.2.1, hm2.2.1, hm1.2.2.1, hm2.2.2.1, h_lt, ?_⟩
  unfold occWriteAdmitted
  cases h_al : s'.active_lease with
  | none => rfl
  | some l =>
    have h_rf_eq : resourceFence s' = l.fencing_token := by
      unfold resourceFence allObservedLeases
      simp [h_al]
    have h_ne : l.fencing_token ≠ stale_tok := by omega
    have h_dec : decide (l.fencing_token = stale_tok) = false := decide_eq_false h_ne
    simp [h_dec]

/--
Theorem 2b: In-Transaction OCC Verification & Fenced Manifest Release/Refresh.
Non-zero `expected_sha` mismatching `tx_disk_sha` fails `claimManifestInTx`,
any stale positive token `0 < t < l.fencing_token` fails `releaseManifestFenced`,
and `refreshManifestExpiry` never shortens `l.expires_ns`.
-/
theorem thm2b_in_tx_occ_and_fenced_manifest_release
    (expected_sha tx_disk_sha caller_cid t : Nat)
    (l : ManifestLease) :
    (expected_sha ≠ 0 ∧ tx_disk_sha ≠ expected_sha →
      claimManifestInTx expected_sha tx_disk_sha = false) ∧
    (0 < t ∧ t < l.fencing_token →
      releaseManifestFenced caller_cid (some t) l = false) ∧
    (∀ new_exp : Nat, l.expires_ns ≤ (refreshManifestExpiry l new_exp).expires_ns) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h_mm
    rcases h_mm with ⟨h_nz, h_ne⟩
    unfold claimManifestInTx
    have h1 : decide (expected_sha = 0) = false := decide_eq_false h_nz
    have h2 : decide (expected_sha = tx_disk_sha) = false :=
      decide_eq_false (fun h => h_ne h.symm)
    rw [h1, h2]
    rfl
  · intro h_stale
    rcases h_stale with ⟨h_pos, h_lt⟩
    unfold releaseManifestFenced
    have h1 : decide (t = 0) = false := decide_eq_false (by omega)
    have h2 : decide (t = l.fencing_token) = false := decide_eq_false (by omega)
    simp [h1, h2]
  · intro new_exp
    exact Nat.le_max_right new_exp l.expires_ns

/--
Theorem 3: Owner-Match & Live-PID Release Protection.
Any foreign caller (`caller_cid ≠ owner_cid`) is unconditionally denied (`false`),
while same-owner releases targeting a protected live OS PID pass if and only if
`force_live_pid = true`, `0 < presented_tok`, and `presented_tok = lease_tok`.
-/
theorem thm3_live_pid_release_protection
    (caller_cid owner_cid caller_pid holder_pid presented_tok lease_tok : Nat)
    (pid_alive protect_same_pid force_live_pid : Bool) :
    (caller_cid ≠ owner_cid →
      externalReleaseAdmitted caller_cid owner_cid caller_pid holder_pid
        pid_alive protect_same_pid force_live_pid presented_tok lease_tok = false) ∧
    (caller_cid = owner_cid →
      holder_pid ≠ 0 →
      (protect_same_pid = true ∨ caller_pid ≠ holder_pid) →
      (externalReleaseAdmitted caller_cid owner_cid caller_pid holder_pid
        true protect_same_pid force_live_pid presented_tok lease_tok = true ↔
        (force_live_pid = true ∧ 0 < presented_tok ∧ presented_tok = lease_tok))) := by
  constructor
  · intro h_foreign
    unfold externalReleaseAdmitted
    have h_ne : decide (caller_cid ≠ owner_cid) = true := decide_eq_true h_foreign
    simp [h_ne]
  · intro h_own h_pid_nz h_prot
    unfold externalReleaseAdmitted
    have h_eq : decide (caller_cid ≠ owner_cid) = false :=
      decide_eq_false (fun h => h h_own)
    have h_p : decide (holder_pid ≠ 0) = true := decide_eq_true h_pid_nz
    have h_guard : (protect_same_pid || decide (caller_pid ≠ holder_pid)) = true := by
      rcases h_prot with h_ps | h_diff
      · rw [h_ps]; rfl
      · have hd : decide (caller_pid ≠ holder_pid) = true := decide_eq_true h_diff
        rw [hd, Bool.or_true]
    dsimp only
    rw [h_eq, h_p, h_guard]
    simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ### Bounded Clock-Skew Mutual Exclusion & Exact-Nanosecond TTL Quantization -/

/-- Bounded multi-node clock skew: `|clk - t_phys| <= delta_clk` over `Nat`. -/
def ClockWithinSkew (t_phys clk delta_clk : Nat) : Prop :=
  t_phys ≤ clk + delta_clk ∧ clk ≤ t_phys + delta_clk

/-- Local-clock safe-stop threshold guarding against `2 * delta_clk` peer skew. -/
def safeStopThreshold (expires_ns delta_clk : Nat) : Nat :=
  expires_ns - 2 * delta_clk

/-- Floor-quantized integer nanosecond lease TTL rejecting sub-nanosecond inputs fail-closed (`none`). -/
def quantizeTtlNs (ttl_num denom : Nat) : Option Nat :=
  let q := ttl_num / denom
  if q = 0 then none else some q

/--
Theorem 2c (Bounded Clock-Skew Safe Mutual Exclusion & Overlap Sharpness):
1. Whenever `2 * delta_clk < ttl_ns`, the owner enjoys a strictly positive safe window
   `acq_A < safeStopThreshold (acq_A + ttl_ns) delta_clk`, and whenever any skewed peer
   observes `expires_ns <= clk_B`, the owner already observes `safe_stop_A <= clk_A`
   (zero simultaneous dual-owner overlap).
2. Sharpness: for any `1 <= delta_clk` and `1 <= ttl_ns`, unguarded local-clock use
   (`clk_A < expires_ns`) admits dual-owner overlap (`clk_A < expires_ns <= clk_B` with
   `clk_B = clk_A + 2 * delta_clk`), and whenever `ttl_ns <= 2 * delta_clk` immediate
   overlap occurs right at `clk_A = acq_A`.
-/
theorem thm2c_clock_skew_safe_mutual_exclusion
    (acq_A ttl_ns delta_clk : Nat)
    (h_delta_pos : 1 ≤ delta_clk)
    (h_ttl_pos : 1 ≤ ttl_ns) :
    let expires_ns := acq_A + ttl_ns
    let safe_stop_A := safeStopThreshold expires_ns delta_clk
    (2 * delta_clk < ttl_ns →
      (acq_A < safe_stop_A) ∧
      (∀ t_phys clk_A clk_B : Nat,
        ClockWithinSkew t_phys clk_A delta_clk →
        ClockWithinSkew t_phys clk_B delta_clk →
        expires_ns ≤ clk_B →
        safe_stop_A ≤ clk_A ∧ ¬(clk_A < safe_stop_A))) ∧
    (∃ t_phys clk_A clk_B : Nat,
      ClockWithinSkew t_phys clk_A delta_clk ∧
      ClockWithinSkew t_phys clk_B delta_clk ∧
      acq_A ≤ clk_A ∧
      clk_A < expires_ns ∧
      expires_ns ≤ clk_B ∧
      clk_B = clk_A + 2 * delta_clk) ∧
    (ttl_ns ≤ 2 * delta_clk →
      ∃ t_phys clk_A clk_B : Nat,
        ClockWithinSkew t_phys clk_A delta_clk ∧
        ClockWithinSkew t_phys clk_B delta_clk ∧
        clk_A = acq_A ∧
        clk_A < expires_ns ∧
        expires_ns ≤ clk_B) := by
  intro expires_ns safe_stop_A
  refine ⟨?_, ?_, ?_⟩
  · intro h_ttl_skew
    constructor
    · dsimp [safe_stop_A, safeStopThreshold, expires_ns]; omega
    · intro t_phys clk_A clk_B hA hB hB_exp
      rcases hA with ⟨hA1, hA2⟩
      rcases hB with ⟨hB1, hB2⟩
      dsimp [safe_stop_A, safeStopThreshold, expires_ns] at *
      have h_ge : acq_A + ttl_ns - 2 * delta_clk ≤ clk_A := by omega
      exact ⟨h_ge, by omega⟩
  · by_cases hge : 2 * delta_clk ≤ ttl_ns
    · let t_phys := expires_ns - delta_clk
      let clk_A := expires_ns - 2 * delta_clk
      let clk_B := expires_ns
      refine ⟨t_phys, clk_A, clk_B, ?_, ?_, ?_, ?_, Nat.le_refl _, ?_⟩
      · unfold ClockWithinSkew; dsimp [t_phys, clk_A, expires_ns]; omega
      · unfold ClockWithinSkew; dsimp [t_phys, clk_B, expires_ns]; omega
      · dsimp [clk_A, expires_ns]; omega
      · dsimp [clk_A, expires_ns]; omega
      · dsimp [clk_A, clk_B, expires_ns]; omega
    · let t2 := acq_A + delta_clk
      refine ⟨t2, acq_A, acq_A + 2 * delta_clk, ?_, ?_, Nat.le_refl _, ?_, ?_, ?_⟩
      · unfold ClockWithinSkew; dsimp [t2]; omega
      · unfold ClockWithinSkew; dsimp [t2]; omega
      · dsimp [expires_ns]; omega
      · dsimp [expires_ns]; omega
      · omega
  · intro h_small_ttl
    let t_phys := acq_A + delta_clk
    let clk_A := acq_A
    let clk_B := acq_A + 2 * delta_clk
    refine ⟨t_phys, clk_A, clk_B, ?_, ?_, rfl, ?_, ?_⟩
    · unfold ClockWithinSkew; dsimp [t_phys, clk_A]; omega
    · unfold ClockWithinSkew; dsimp [t_phys, clk_B]; omega
    · dsimp [clk_A, expires_ns]; omega
    · dsimp [clk_B, expires_ns]; omega

/--
Theorem 2d (Heartbeat Renewal Liveness & Exact-Nanosecond TTL Quantization Bounds):
1. Under `P_hb + L_rpc + 2 * delta_clk < ttl_ns`, any heartbeat renewal completing by
   `clk_A <= acq_A + P_hb + L_rpc` finishes strictly before any peer observes expiry (`clk_B < expires_ns`).
2. At exact equality `ttl_eq = P_hb + L_rpc + 2 * delta_clk`, a valid skewed peer can prematurely reap.
3. Integer floor quantization `quantizeTtlNs` collapses any rational in `[K, K + 1)` onto `some K`
   and rejects sub-nanosecond inputs fail-closed as `none` (matching `INVALID_TTL` in `conv-mesh` v1.2.2),
   while enforcing `P_hb + L_rpc + 2 * delta_clk < min_ttl_ns` certifies both skew mutual exclusion
   and heartbeat renewal liveness on every admitted quantized TTL `q_ns >= min_ttl_ns`.
-/
theorem thm2d_heartbeat_liveness_and_ttl_ns_quantization
    (acq_A ttl_ns P_hb L_rpc delta_clk min_ttl_ns : Nat)
    (h_hb_strict : P_hb + L_rpc + 2 * delta_clk < ttl_ns)
    (h_min_liveness_floor : P_hb + L_rpc + 2 * delta_clk < min_ttl_ns) :
    let expires_ns := acq_A + ttl_ns
    (∀ t_phys clk_A clk_B : Nat,
      ClockWithinSkew t_phys clk_A delta_clk →
      ClockWithinSkew t_phys clk_B delta_clk →
      clk_A ≤ acq_A + P_hb + L_rpc →
      clk_B < expires_ns) ∧
    (∀ ttl_eq : Nat, ttl_eq = P_hb + L_rpc + 2 * delta_clk →
      ∃ t_phys clk_A clk_B : Nat,
        ClockWithinSkew t_phys clk_A delta_clk ∧
        ClockWithinSkew t_phys clk_B delta_clk ∧
        clk_A = acq_A + P_hb + L_rpc ∧
        acq_A + ttl_eq ≤ clk_B) ∧
    (∀ K ttl_num denom : Nat, 1 ≤ K → 0 < denom →
      K * denom ≤ ttl_num → ttl_num < (K + 1) * denom →
      quantizeTtlNs ttl_num denom = some K) ∧
    (∀ ttl_num denom : Nat, 0 < ttl_num → ttl_num < denom →
      quantizeTtlNs ttl_num denom = none) ∧
    (∀ q_ns : Nat, min_ttl_ns ≤ q_ns →
      2 * delta_clk < q_ns ∧ P_hb + L_rpc + 2 * delta_clk < q_ns) := by
  intro expires_ns
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t_phys clk_A clk_B hA hB hA_le
    rcases hA with ⟨hA1, hA2⟩
    rcases hB with ⟨hB1, hB2⟩
    dsimp [expires_ns]
    omega
  · intro ttl_eq h_eq
    let clk_A := acq_A + P_hb + L_rpc
    let t_phys := clk_A + delta_clk
    let clk_B := clk_A + 2 * delta_clk
    refine ⟨t_phys, clk_A, clk_B, ?_, ?_, rfl, ?_⟩
    · unfold ClockWithinSkew; dsimp [t_phys, clk_A]; omega
    · unfold ClockWithinSkew; dsimp [t_phys, clk_B, clk_A]; omega
    · dsimp [clk_B, clk_A]; omega
  · intro K ttl_num denom hK hden hgt hlt
    have hdm : denom * (ttl_num / denom) + ttl_num % denom = ttl_num := Nat.div_add_mod ttl_num denom
    have hmod : ttl_num % denom < denom := Nat.mod_lt ttl_num hden
    have hq_ge : K ≤ ttl_num / denom := by
      by_cases hltq : ttl_num / denom < K
      · have hle1 : (ttl_num / denom + 1) * denom ≤ K * denom :=
          Nat.mul_le_mul_right denom (by omega)
        have hmul_comm : (ttl_num / denom) * denom = denom * (ttl_num / denom) := Nat.mul_comm _ _
        have hadd_mul : (ttl_num / denom + 1) * denom = (ttl_num / denom) * denom + denom := by
          rw [Nat.add_mul]; simp
        omega
      · omega
    have hq_lt : ttl_num / denom < K + 1 := by
      by_cases hge1 : K + 1 ≤ ttl_num / denom
      · have hle2 : (K + 1) * denom ≤ (ttl_num / denom) * denom :=
          Nat.mul_le_mul_right denom hge1
        have hmul_comm : (ttl_num / denom) * denom = denom * (ttl_num / denom) := Nat.mul_comm _ _
        omega
      · omega
    have hdiv_eq : ttl_num / denom = K := by omega
    have hK_ne : K ≠ 0 := by omega
    unfold quantizeTtlNs
    simp [hdiv_eq, hK_ne]
  · intro ttl_num denom _ h_lt
    have h_div : ttl_num / denom = 0 := Nat.div_eq_of_lt h_lt
    unfold quantizeTtlNs
    simp [h_div]
  · intro q_ns hq
    exact ⟨by omega, by omega⟩

end ConvMeshSpec
