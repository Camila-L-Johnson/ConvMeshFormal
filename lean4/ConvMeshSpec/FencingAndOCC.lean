/-
ConvMeshSpec/FencingAndOCC.lean
===============================
Module 1 of the zero-Mathlib Lean 4 v4.30.0 formalization for `conv-mesh`.
Models hard-exclusive lockfile leases with bounded TTLs, monotonic fencing
tokens, SHA-256 optimistic concurrency control (OCC), multi-step store
reachability with derived interval mutual exclusion, and live-PID external
release protection.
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

/-- Store state for a single hard-exclusive manifest resource. -/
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

/-- Strict chronological/fencing separation across a history of lease intervals. -/
def LeaseHistoryOrdered : List ManifestLease → Prop
  | [] => True
  | l :: rest =>
    (∀ prev ∈ rest, prev.fencing_token < l.fencing_token ∧ prev.expires_ns ≤ l.acquired_ns) ∧
    LeaseHistoryOrdered rest

/-- Fencing + SHA-256 OCC write admission predicate. -/
def occWriteAdmitted
    (holder_cid holder_tok expected_sha : Nat)
    (st : ManifestStoreState) : Bool :=
  match st.active_lease with
  | none => false
  | some l =>
    decide (l.owner_cid = holder_cid) &&
    decide (l.fencing_token = holder_tok) &&
    decide (holder_tok = st.global_fence) &&
    decide (0 < holder_tok) &&
    decide (st.current_sha256 = expected_sha)

/-- External release admission predicate guarding live foreign OS processes. -/
def externalReleaseAdmitted
    (caller_cid owner_cid holder_pid : Nat)
    (pid_alive force_live_pid : Bool)
    (presented_tok lease_tok : Nat) : Bool :=
  if decide (caller_cid = owner_cid) then
    true
  else if decide (holder_pid = 0) || !pid_alive then
    true
  else
    force_live_pid && decide (0 < presented_tok) && decide (presented_tok = lease_tok)

/-- Protocol actions on the hard-exclusive manifest store. -/
inductive ManifestAction where
  | grantFresh (owner_cid pid now_ns ttl_ns : Nat)
  | reapAndGrant (owner_cid pid now_ns ttl_ns : Nat) (holder_pid_alive : Bool)
  | renewSameOwner (caller_cid now_ns new_exp_ns : Nat)
  | commitWrite (caller_cid tok expected_sha new_sha : Nat)
  | releaseLease (caller_cid now_ns : Nat) (pid_alive force_live : Bool) (presented_tok : Nat)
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
      (cid now_ns : Nat) (pid_alive force_live : Bool) (presented_tok : Nat)
      (h_held : st.active_lease = some l)
      (h_clk : st.clock_ns ≤ now_ns)
      (h_ok : externalReleaseAdmitted cid l.owner_cid l.pid pid_alive force_live presented_tok l.fencing_token = true) :
      ManifestStep st (.releaseLease cid now_ns pid_alive force_live presented_tok)
        { st with
          clock_ns := now_ns
          active_lease := none
          closed_leases := { l with expires_ns := min l.expires_ns now_ns } :: st.closed_leases }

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
    0 < l.fencing_token ∧ l.fencing_token = st.global_fence ∧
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
    StoreFenceInv s2 ∧ s1.global_fence ≤ s2.global_fence ∧ s1.clock_ns ≤ s2.clock_ns := by
  rcases h_inv with ⟨h_lease, h_closed, h_ord, h_comm⟩
  cases h_step with
  | grant_fresh cid pid now_ns ttl_ns h_free h_clk h_ttl =>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by dsimp; omega, h_clk⟩
    · intro l hl
      simp only [Option.some.injEq] at hl
      subst hl
      exact ⟨by dsimp; omega, rfl, by dsimp; omega, Nat.le_refl _⟩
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
  | reap_and_grant l0 cid pid now_ns ttl_ns alive h_held h_clk h_reap h_ttl =>
    have hl0 := h_lease l0 h_held
    unfold allObservedLeases at h_ord
    rw [h_held] at h_ord
    rcases h_ord with ⟨h_l0_prev, h_closed_ord⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by dsimp; omega, h_clk⟩
    · intro l hl
      simp only [Option.some.injEq] at hl
      subst hl
      exact ⟨by dsimp; omega, rfl, by dsimp; omega, Nat.le_refl _⟩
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
  | renew_same l0 cid now_ns new_exp h_held h_owner h_clk =>
    have hl0 := h_lease l0 h_held
    unfold allObservedLeases at h_ord
    rw [h_held] at h_ord
    rcases h_ord with ⟨h_l0_prev, h_closed_ord⟩
    refine ⟨⟨?_, ?_, ?_, h_comm⟩, Nat.le_refl _, h_clk⟩
    · intro l hl
      simp only [Option.some.injEq] at hl
      subst hl
      exact ⟨hl0.1, hl0.2.1, Nat.lt_of_lt_of_le hl0.2.2.1 (Nat.le_max_right new_exp l0.expires_ns), Nat.le_trans hl0.2.2.2 h_clk⟩
    · intro c hc
      have h_prev := h_closed c hc
      exact ⟨h_prev.1, h_prev.2.1, Nat.le_trans h_prev.2.2 h_clk⟩
    · unfold allObservedLeases
      exact ⟨h_l0_prev, h_closed_ord⟩
  | commit_write cid tok exp_sha new_sha h_ok =>
    refine ⟨⟨h_lease, h_closed, h_ord, ?_⟩, Nat.le_refl _, Nat.le_refl _⟩
    intro c hc
    cases hc with
    | head =>
      unfold occWriteAdmitted at h_ok
      cases h_al : s1.active_lease with
      | none => simp [h_al] at h_ok
      | some l =>
        simp [h_al] at h_ok
        rcases h_ok with ⟨⟨⟨⟨_, _⟩, h_gf⟩, h_pos⟩, _⟩
        exact ⟨h_pos, by dsimp; omega⟩
    | tail _ h_in =>
      exact h_comm c h_in
  | release_lease l0 cid now_ns alive force ptok h_held h_clk h_ok =>
    have hl0 := h_lease l0 h_held
    unfold allObservedLeases at h_ord
    rw [h_held] at h_ord
    rcases h_ord with ⟨h_l0_prev, h_closed_ord⟩
    refine ⟨⟨?_, ?_, ?_, h_comm⟩, Nat.le_refl _, h_clk⟩
    · intro l hl; simp at hl
    · intro c hc
      cases hc with
      | head =>
        exact ⟨hl0.1, by dsimp; omega, Nat.min_le_right l0.expires_ns now_ns⟩
      | tail _ hc_tl =>
        have h_prev := h_closed c hc_tl
        exact ⟨h_prev.1, h_prev.2.1, Nat.le_trans h_prev.2.2 h_clk⟩
    · unfold allObservedLeases
      exact ⟨h_l0_prev, h_closed_ord⟩

private theorem storeReachable_mono {s0 s : ManifestStoreState}
    (h_inv0 : StoreFenceInv s0) (h_reach : ManifestReachable s0 s) :
    StoreFenceInv s ∧ s0.global_fence ≤ s.global_fence ∧ s0.clock_ns ≤ s.clock_ns := by
  induction h_reach with
  | refl => exact ⟨h_inv0, Nat.le_refl _, Nat.le_refl _⟩
  | step _ h_step ih =>
    have hs := storeFenceInv_step ih.1 h_step
    exact ⟨hs.1, Nat.le_trans ih.2.1 hs.2.1, Nat.le_trans ih.2.2 hs.2.2⟩

/--
Theorem 1: Hard-Exclusive Manifest Mutual Exclusion & Multi-Step Store Soundness.
Derived directly from `ManifestReachable (ManifestStoreState.init sha0) st`
with ZERO external non-overlap hypotheses:
(1) Any two leases `l1, l2 ∈ allObservedLeases st` simultaneously active at
    timestamp `t` are identical (`l1 = l2`, hence `l1.owner_cid = l2.owner_cid`).
(2) `StoreFenceInv st` holds inductively along every finite execution.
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
(1) Along any reachable trace `s0 ->* s ->* s'`, `global_fence` is monotonic
    (`s0.global_fence ≤ s.global_fence ≤ s'.global_fence`).
(2) Once `s.global_fence` advances strictly past `stale_tok`, every subsequent
    reachable store state `s'` rejects `stale_tok` (`occWriteAdmitted = false`),
    preventing delayed stale holders from committing writes forever.
-/
theorem thm2_fencing_token_monotonic_invalidation
    (s0 s s' : ManifestStoreState)
    (holder_cid stale_tok expected_sha : Nat)
    (h_inv0 : StoreFenceInv s0)
    (h_reach1 : ManifestReachable s0 s)
    (h_reach2 : ManifestReachable s s')
    (h_stale : stale_tok < s.global_fence) :
    s0.global_fence ≤ s.global_fence ∧
    s.global_fence ≤ s'.global_fence ∧
    stale_tok < s'.global_fence ∧
    occWriteAdmitted holder_cid stale_tok expected_sha s' = false := by
  have hm1 := storeReachable_mono h_inv0 h_reach1
  have hm2 := storeReachable_mono hm1.1 h_reach2
  have h_lt : stale_tok < s'.global_fence := Nat.lt_of_lt_of_le h_stale hm2.2.1
  refine ⟨hm1.2.1, hm2.2.1, h_lt, ?_⟩
  unfold occWriteAdmitted
  cases h_al : s'.active_lease with
  | none => rfl
  | some l =>
    have h_ne : stale_tok ≠ s'.global_fence := by omega
    have h_dec : decide (stale_tok = s'.global_fence) = false := decide_eq_false h_ne
    simp [h_dec]

/--
Theorem 3: Live-PID External Release Protection.
For a foreign caller (`caller_cid != owner_cid`) targeting a live OS process
(`holder_pid != 0` and `pid_alive = true`), `externalReleaseAdmitted` passes
if and only if `force_live_pid = true`, `0 < presented_tok`, and
`presented_tok = lease_tok` (blocking blind force kills and stale tokens).
-/
theorem thm3_live_pid_release_protection
    (caller_cid owner_cid holder_pid presented_tok lease_tok : Nat)
    (force_live_pid : Bool)
    (h_foreign : caller_cid ≠ owner_cid)
    (h_pid_nz : holder_pid ≠ 0) :
    externalReleaseAdmitted caller_cid owner_cid holder_pid true force_live_pid presented_tok lease_tok = true ↔
      (force_live_pid = true ∧ 0 < presented_tok ∧ presented_tok = lease_tok) := by
  unfold externalReleaseAdmitted
  have h_c : decide (caller_cid = owner_cid) = false := decide_eq_false h_foreign
  have h_p : decide (holder_pid = 0) = false := decide_eq_false h_pid_nz
  simp [h_c, h_p, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

end ConvMeshSpec
