# Proof Walkthrough: Zero-Mathlib Lean 4 `ConvMeshSpec`

This guide maps every audited declaration in `ConvMeshSpec` `v1.3.0` to a one-sentence plain-English guarantee for `conv-mesh v1.2.2` on `leanprover/lean4:v4.30.0` (zero Mathlib). The library spans `7,516` domain lines of code (LOC) across 8 modules plus `178` LOC in `AxiomCheck.lean` (`7,694` combined LOC; `135` source theorems), alongside `328` LOC in `TraceMonitorMain.lean` compiled to the native `trace_monitor` executable.

## 1. Plain-English Guide to the 8 Proof Modules (`40/40` Primary Declarations)

### Module 1: `FencingAndOCC.lean` (`699` LOC)
- `thm1_manifest_mutual_exclusion`: Derived purely from `ManifestReachable` with zero external non-overlap hypotheses, any two leases active at timestamp `t` are identical (`l1 = l2`) and satisfy `StoreFenceInv`.
- `thm2_fencing_token_monotonic_invalidation`: Along any reachable trace (including sibling `tickGlobalFence` advances), both `global_fence` and `resourceFence` advance monotonically and stale tokens below `resourceFence` are permanently denied by `occWriteAdmitted`.
- `thm2b_in_tx_occ_and_fenced_manifest_release`: Inside `BEGIN IMMEDIATE`, `claimManifestInTx` rejects mismatched non-zero digests, `releaseManifestFenced` rejects stale positive tokens, and `refreshManifestExpiry` never shortens `expires_ns`.
- `thm2c_clock_skew_safe_mutual_exclusion`: Under bounded multi-node clock skew `delta_clk` with `2 * delta_clk < ttl_ns`, `safeStopThreshold` yields a strictly positive safe window and eliminates dual-owner overlap; without it overlap is sharp.
- `thm2d_heartbeat_liveness_and_ttl_ns_quantization`: Heartbeat renewals complete strictly before peer expiry whenever `P_hb + L_rpc + 2 * delta_clk < ttl_ns`, equality admits premature reap, and integer floor quantization `quantizeTtlNs` maps `[K, K + 1)` onto `Option.some K` while rejecting sub-nanosecond inputs fail-closed (`Option.none`), preserving both bounds above `min_ttl_ns`.
- `thm3_live_pid_release_protection`: Foreign callers (`caller_cid != owner_cid`) are unconditionally denied, while same-owner releases targeting a protected live OS PID succeed iff `force_live_pid = true` and `0 < presented_tok = lease_tok`.

### Module 2: `HierarchicalSlotsAndHealth.lean` (`1175` LOC)
- `thm4_hierarchical_drain_exclusion`: Under fixed global thresholds `cfg`, holding `EXCLUSIVE_DRAIN` implies `active_children = 0`, blocks child claims while draining, and requires zero active children to admit a fresh drain.
- `thm5_health_gated_tainted_recovery`: Under global `cfg`, any failed release health probe enters `TAINTED_RECOVERY`, blocks all `k` queued waiters, rejects premature clears, and persists across sibling releases until a verified clean `clearTaint`.
- `thm5b_batch_eviction_preserves_parent_taint`: During batch dead-PID eviction (`batchEvict`), any dead health-gated child failing health verification keeps the parent in `TAINTED_RECOVERY` and blocks `drainAdmitted` even if live children drop to zero.
- `thm5c_multichild_taint_set_clear_completeness`: For distinct tainted children `c1 != c2`, clearing only `c1` preserves `TAINTED_RECOVERY`, clearing both in either order at zero active children restores `cleanFree`, and child clears never clear a `directParent` taint.
- `thm6_monotonic_lease_renewal_and_reap`: Every same-owner renewal preserves `fencing_token` without shortening expiry, foreign renewals are impossible, and expired or dead-PID leases admit `reap_and_regrant` with strictly advancing token and positive TTL.
- `thm6b_hierarchical_wait_queue_bounded_drain_liveness`: While `drain_waiters > 0`, new child admissions are blocked so `active_children` never rises, and exactly `active_children` clean releases reach `active_children = 0` with `drainAdmitted = true`.
- `thm6c_nonangelic_forest_drain_liveness`: Across an arbitrary-width child forest with bounded CAS retry budget `r_cas`, every `FairDrainStep` preserves `ForestSafeInv` and strictly decreases `drainRank`, guaranteeing bounded convergence to `exclusive_drain` once held children expire.
- `thm6d_hung_child_impossibility`: Even with full healthy peer progress, any persistently held, pending-taint, or tainted-recovery child renders `exclusive_drain` unreachable across all multi-step traces.

### Module 3: `MergeQueueAndDelegation.lean` (`240` LOC)
- `thm7_merge_queue_cas_linearizability`: Along every reachable merge-queue trace, `merged_branches.length = tip`, all merged branch IDs remain pairwise distinct, `tip` is monotonic, and every admitted commit holds `merge_queue` with CAS `observed_base = tip`.
- `thm8_delegated_cas_single_use_and_rollback`: Exact-string delegated transfer rejects prefix spoofs, requires OCC match, clears delegation to `none` after single use while advancing `fencing_token`, and rolls back atomically on failure.

### Module 4: `NatsRefinement.lean` (`1110` LOC)
- `thm12_nats_multikey_cas_refines_atomic_tree`: Concrete NATS multi-key CAS steps preserve `NatsTreeInv` and stutter-refine atomic `TreeStep cfg`, pending taint blocks both drain and child claims, and partitions deny unsafe local SQLite fallback by default.
- `thm12b_writeahead_pending_taint_and_parent_clear_barrier`: Single-key write-ahead pending-taint staging preserves `WriteAheadInv`, enforces strict tainted-child parent-clear barriers, reconciles `k` pending taints in `<= 4k` steps, and proves counterexamples when write-ahead staging or child-taint checks are dropped.
- `thm12c_bounded_cas_reconciliation_ranking_and_livelock`: Bounded per-entry CAS retries strictly decrease `reconcileRank` to materialize `tainted_recovery`, whereas unbounded CAS conflicts admit an infinite livelock trace preserving `CasSafeInv`.
- `thm12d_finite_writer_cas_bound`: Constructive finite-writer progress deriving `r_cas := N` directly from `N` pre-admitted active peer writers under blocked child admission, proving bounded convergence in `<= |Q| + N` steps while discharging `CasSafeInv`.

### Module 5: `MailboxCacheAndTrust.lean` (`866` LOC)
- `thm9_mailbox_at_most_once_bounded_wakeup`: Recorded `(msg_id, recipient_cid)` deliveries remain suppressed after arbitrary ledger prepends, closed/non-target/expired messages are denied, and batch counts stay `<= min(unread, 3)`.
- `thm9b_concurrent_mailbox_claim_and_sidecar_liveness`: Serialized transactional claims on identical keys never both emit, uncommitted claims leave the ledger unchanged, and remaining open asks keep the wakeup sidecar active.
- `thm10_zero_gossip_prefix_cache_invariance`: Under `gossip_injection = false` when hooks do not mutate prior turns, quiet turns emit `0` dynamic hook bytes, `preservedTurnCount + activeEventCount = T`, and total injected bytes equal `activeEventCount * notice_bytes`.
- `thm10b_prefix_cache_and_tail_bound`: Over `PromptState` and `longestCommonPrefixLen`, proves both `<= 2 * U` mutable-prefix invalidations (strictly below `T` gossip when `2 * U < T`) and append-only unread-once tail growth `<= 3 * unique_asks.length * b_max` independent of `T`.
- `thm11a_two_tier_trust_pin_execution_safety`: Executable Tier-B capabilities run if and only if a positive user-pinned SHA-256 hash exactly matches `.conv_mesh.toml`.
- `thm11b_zero_code_ast_scrub_noninterference`: Non-circular Goguen--Meseguer non-interference over the 5-value `AstNodeKind` enum guarantees identical raw structural geometry produces identical `scrubFileStrict` output with `copied_source_bytes = 0`.
- `thm11c_bundle_pipeline_noninterference_and_triage_integrity`: Bundles with identical `SameBundlePublicShape` emit identical strict-scrubbed outputs (masking non-allowlisted exceptions), and triage admits iff privacy, replay, and fingerprint checks all pass.
- `thm11d_depth1_forest_and_tierB_precedence`: Valid depth-1 slot forests have zero self-loops, zero depth-2 chains, and a unique parent per child, while untrusted repositories always resolve Tier-B settings to defaults.
- `thm11e_delimited_release_and_self_audit_sound`: Explicit delimited-release factorization `scrubFileStrict = renderOutline o extractOutline` (`SameAstTopology <-> extractOutline` equality) paired with exact IFF soundness of computable `selfAuditPrivacy` and deterministic rejection of leaky bundles.

### Module 6: `CoupledProductAutomaton.lean` (`1631` LOC)
- `thm13a_coupled_four_subsystem_safety_invariance`: Every coupled multi-step trace `ProductStar` preserves `ProductSafeInv` jointly across multi-resource `manifests : List (Nat x ActiveManifestLease)`, bounded clock skew, skew-bounded `MergeQueueLease` tip-chaining, and an arbitrary-width slot forest.
- `thm13b_simultaneous_expiry_merge_skew_exclusion`: An owner committing inside `safeStopThreshold` on both `merge_queue_owner` and every active owner manifest excludes skewed peer expiry while advancing `tip` by `1` and certifying `CoupledCommitValid`.
- `thm13c_cross_subsystem_taint_blocks_merge_and_drain`: Shared `global_fence` and `t_phys` are monotonic, retired lease tokens stay strictly below active tokens on each resource, and any child/parent taint blocks both `exclusive_drain` and merge-queue `tip` advancement.
- `thm13d_uncoupled_and_skew_violation_cex`: Proves sharpness of coupled guards: `+1 ns` skew breach admits overlap, dropping `NoChildTaintedOrPending` admits a merge commit breaking `ProductSafeInv`, and commit guards are load-bearing.
- `thm13e_writeahead_nats_refines_coupled_product`: Projects `WriteAheadInv` states into `ProductSafeInv` via `absWriteAheadToProduct`, simulates all 14 single-key `WriteAheadNatsStep` transitions into `ProductStar`, and propagates cross-subsystem taint barriers onto both `exclusive_drain` and `tip`.

### Module 7: `TraceMonitor.lean` (`1136` LOC, + `328` LOC `TraceMonitorMain.lean`)
- `thm14_trace_monitor_sound_and_complete`: Proves computable total validators `checkProductInv`, `checkProductStep`, and `checkProductTrace` exact IFF equivalents of `ProductSafeInv`, `ProductActionStep`, and `ProductTraceValid` with state-by-state safety propagation, compiled to native executable `trace_monitor` (zero `partial`/`unsafe`).

### Module 8: `Witnesses.lean` (`659` LOC)
- `witness_four_axis_benchmark_regime`: Constructively instantiates Theorems 1--7, 9, and 10 on the concrete 4-axis benchmark regime (`N=32`, `T=20`, `U=1`, `k=8`, `W=4`) with live-PID and stale-reap checks.
- `witness_trust_pin_and_scrub_noninterference`: Constructively instantiates Theorems 8, 11a, and 11b on CID prefix-spoof rejection, tampered pins, and secret-versus-public structural scrubbing.
- `witness_a1_a7_hardened_protocol_regime`: Constructively instantiates Theorems 2b, 5b, 5c, 6b, 9b, 11c, 11d, and 12 across in-tx OCC, sibling fence ticks, batch eviction, multi-child clears, drain liveness, NATS refinement, mailbox claims, and triage.
- `witness_coupled_skew_liveness_and_writeahead`: Constructively instantiates Theorems 2c, 2d, 6c, 6d, 12b, 12c, and 13a--13d across skew-safe OCC, TTL quantization, forest drain liveness, hung-child impossibility, write-ahead NATS staging, bounded-CAS ranking, and coupled 4-subsystem transitions.
- `witness_v130_monitor_and_bridge`: Constructively instantiates Theorems 13e, 14 (4-step `checkProductTrace = true` + guard-violating step rejection), 12d (`r_cas := 3`), 10b (`PromptState` LCP/tail bounds), and 11e (`selfAuditPrivacy` soundness and leak rejection).

## 2. Module-Provenance Axiom Audit, 29-Audit Z3 Cross-Checks & Live `trace_monitor`

- **`AxiomCheck.lean` (`178` LOC):** Audits all `40/40` primary declarations plus `1,270` elaborated `.thmInfo`, `1,316` `.defnInfo`, and `81` `.recInfo` constants (alongside every `.inductInfo` and `.ctorInfo` constant) owned by `ConvMeshSpec` strictly within `[propext, Classical.choice, Quot.sound]`, while also blocking `unsafe`, `@[implemented_by]`, and `@[extern]` overrides. `scripts/run_axiom_negative_tests.py` confirms `12/12` hostile injections fail with `AUDIT FAILED:` and a Lean `claim_drain` guard-removal mutation-kill breaks elaboration.
- **`diagnostics/z3_smt_crosscheck.py` (`29/29` PASS):** Independently cross-checks all 35 domain theorems in Z3 `5.1.0` (`87` queries: `unsat` safety, reachable `sat` witness, and guard-removal `sat` counterexample, with up to `k=4` bounded model checking).
- **`diagnostics/trace_monitor_report.json` (`PASS`):** Compiled Lean 4 `trace_monitor` validates `32/32` live Windows SQLite steps (`8.602 ms`, `16` live DB/Git `EXPECT_STATE` checkpoints) and `32/32` live Linux/NATS steps (`3.224 ms`, `16` live NATS KV/Git `EXPECT_STATE` checkpoints) safe while rejecting `3/3` tampered traces (`STEP_GUARD_VIOLATION` at steps `9` and `7`, plus `STATE_MISMATCH` at step `7`).

## 3. Verified Key References

1. H. Lyu et al., "CoAgent: Concurrency Control for Multi-Agent Systems," arXiv:2606.15376, 2026.
2. M. Liu et al., "Multi-agent Collaboration with State Management," arXiv:2605.20563, 2026.
3. G. Destefanis and T. Aste, "When Agents Coordinate: Measuring Coordination in Multi-Agent AI Coding," arXiv:2608.16801, 2026.
4. P. Deligiannis et al., "Compose: Orchestrating Coding Agents for Large-Scale Multi-Repository Code Migrations," arXiv:2612.06202, 2026.
5. S. Qiu et al., "MAServeBench: Benchmarking Multi-Agent LLM Serving Systems with Hierarchical Collaboration Workloads," arXiv:2610.40293, 2026.
6. T. Le et al., "SWE-EVO: Benchmarking Coding Agents in Long-Horizon Software Evolution Scenarios," arXiv:2512.18470, 2025.
7. H. T. Kung and J. T. Robinson, "On Optimistic Methods for Concurrency Control," ACM TODS, 6(2):213-226, 1981.
8. C. Gray and D. R. Cheriton, "Leases: An Efficient Fault-Tolerant Mechanism for Distributed File Cache Consistency," ACM SOSP, pp. 202-210, 1989.
9. M. P. Herlihy and J. M. Wing, "Linearizability: A Correctness Condition for Concurrent Objects," ACM TOPLAS, 12(3):463-492, 1990.
10. J. A. Goguen and J. Meseguer, "Security Policies and Security Models," IEEE S&P, pp. 11-20, 1982; A. Sabelfeld and A. C. Myers, "A Model for Delimited Information Release," ISSS 2003, LNCS 3233, pp. 174-191, 2004.
11. L. de Moura and S. Ullrich, "The Lean 4 Theorem Prover and Programming Language," CADE 28, LNCS 12699, pp. 625-635, 2021.
12. L. de Moura and N. Bjorner, "Z3: An Efficient SMT Solver," TACAS, LNCS 4963, pp. 337-340, 2008.
13. M. Nikolaev, "Claim Plane: Enforceable Change Intents and Dynamic Scope for Parallel Coding Agents," arXiv:2607.21909, 2026.
14. H. Zhao, "Aegis OS: A Transactional Multi-Tenant Operating System Runtime for Eliminating Authorization Fatigue in Autonomous Coding Agents," arXiv:2611.08516, 2026.
15. S. Cho and D. Lee, "AgentRoom: Concurrent Multi-Agent Coding in a CRDT-Backed Shared Workspace," NeurIPS 2026 (arXiv:2608.23740), 2026.
16. R. Mediratta et al., "Decentralized Multi-Agent Coordination and Communication in Shared Codebases (ParallACT)," arXiv:2611.00314, 2026.
17. P. Barbaste et al., "Harness Engineering: Anatomy, Architecture, and Evolution of Coding Agents," arXiv:2609.00006, 2026.
18. S. Khan, "S-Bus: Automatic Read-Set Reconstruction for Multi-Agent LLM State Coordination," arXiv:2605.17076, 2026.
