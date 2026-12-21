# conv-mesh: Formally Verified, Zero-Dependency Concurrency Control for Multi-Agent Coding

[![Verify ConvMeshSpec, Z3, Figures, Blueprint & PDF](https://github.com/Camila-L-Johnson/ConvMeshFormal/actions/workflows/verify.yml/badge.svg)](https://github.com/Camila-L-Johnson/ConvMeshFormal/actions/workflows/verify.yml)

## What Is This?

When you run two or more AI coding agents at the same time on one local repository---such as Antigravity, Claude Code, Cursor, or Codex CLI---they share the same files and hardware. Without a local safety layer, those agents can overwrite each other's lockfiles, clash on Git merges, crash each other's GPU jobs, and break prompt caches.

This repository holds the paper and standalone **Lean 4 (`v4.30.0`)** formal proof suite (`ConvMeshSpec` `v1.3.0`) for **[`conv-mesh` `v1.2.2`](https://github.com/Camila-L-Johnson/ConvMesh)**. Every core safety rule---including a multi-resource four-subsystem coupled product automaton, a 14-step write-ahead NATS simulation bridge, and a compiled sound-and-complete `trace_monitor` executable---is machine-checked in pure Lean 4 with **zero Mathlib downloads** and cross-checked with Z3.

- **Author:** Camila L. Johnson (ORCID [`0009-0000-3565-9014`](https://orcid.org/0009-0000-3565-9014)).
- **License:** Apache License, Version 2.0 (`Apache-2.0`).
- **Repositories & Blueprint:**
  - Formal Specification & Paper: [`ConvMeshFormal`](https://github.com/Camila-L-Johnson/ConvMeshFormal)
  - Standalone Runtime Package: [`ConvMesh`](https://github.com/Camila-L-Johnson/ConvMesh)
  - Interactive HTML5/SVG Proof Blueprint: <https://camila-l-johnson.github.io/ConvMeshFormal/>
  - Related Self-Bounding CBF Formalization: [`SelfBoundingACICBF`](https://github.com/Camila-L-Johnson/SelfBoundingACICBF)
- **Community & Security Channels:**
  - Bugs & Diagnostic Bundles: [ConvMesh Issues](https://github.com/Camila-L-Johnson/ConvMesh/issues) | [ConvMeshFormal Issues](https://github.com/Camila-L-Johnson/ConvMeshFormal/issues)
  - Q&A & Research Outreach: [ConvMesh Discussions](https://github.com/Camila-L-Johnson/ConvMesh/discussions)
  - Security Disclosures: [`SECURITY.md`](SECURITY.md) (via [GitHub Private Vulnerability Reporting](https://github.com/Camila-L-Johnson/ConvMeshFormal/security/advisories/new))
- **Proof Size:** 8 domain modules (`7,516` domain lines of code, LOC) plus `AxiomCheck.lean` (`172` LOC), totaling `7,688` combined LOC (alongside `328` LOC in `TraceMonitorMain.lean` compiled to the native `trace_monitor` executable with zero `partial`/`unsafe`). It certifies `40` primary declarations within `135` source theorems (`190` definitions/abbreviations, `70` structures/inductives; `1,270` `.thmInfo`, `1,316` `.defnInfo`, and `81` `.recInfo` elaborated constants audited exhaustively via `AxiomCheck.lean`) with zero `sorry`, zero custom axioms, `9/9` hostile injections rejected plus a Lean `claim_drain` guard-removal mutation-kill, and `-DwarningAsError=true`.
- **Independent Cross-Checks & Cross-OS Benchmarks:** `29/29` theorem-level tri-query Z3 `5.1.0` Satisfiability Modulo Theories (SMT) audits (`87` solver queries, up to `k=4` bounded model checking: safety refutation, reachable witness, and guard-removal counterexample), replicated clean-room `v1.2.2` benchmarks across Windows AMD64 (`bench_report.json`: `66.606 ms` RO / `109.039 ms` RW / `0.550 ms` in-proc; `0` split-brain vs `570` lost updates across `N=2..32`, 10 waves/$N$; `n=20` stale-PID reap `1.821 ms`; `12/12` merges in `1,838.250 ms` avg; `95.0%` quiet turns / `96.71%` byte cut; `8/8` simulated fault containment vs `0/8` control) and Ubuntu 24.04 Linux + live NATS JetStream Axis 2e (`bench_report_linux.json`: `28.346 ms` default RO / `0.146 ms` in-proc; `0.898 ms` reap; `12/12` merges in `426.443 ms` avg; NATS slot `8.288 ms`, write-ahead taint `48.259 ms` with `20/20` parent-clear rejections, `10x4` OCC `8.316 ms` with `0` split-brain), live Lean 4 `trace_monitor` certification (`trace_monitor_report.json`: `31/31` Windows + `31/31` Linux/NATS steps certified safe; `2/2` tampered traces rejected with `STEP_GUARD_VIOLATION`), `5` vector PDF figures, a static `40`-node HTML5/SVG proof blueprint, and an acyclic parity checker.

## Quick Verification Commands

Run these steps from this folder to re-verify the proofs, `trace_monitor` binary, negative injections, solver checks, figures, blueprint, and paper parity from scratch:

```bash
# 1. Compile zero-Mathlib Lean 4 ConvMeshSpec, trace_monitor, axiom audit & 9x hostile injections + mutation-kill
cd lean4 && lake build && lake build trace_monitor && lake env lean -DwarningAsError=true ConvMeshSpec/AxiomCheck.lean
cd .. && python3 scripts/run_axiom_negative_tests.py

# 2. Run 29-audit Z3 tri-query cross-checks (normal Python and -O)
python3 diagnostics/z3_smt_crosscheck.py --no-write
python3 -O diagnostics/z3_smt_crosscheck.py --no-write

# 3. Regenerate vector figures + blueprint, verify paper parity, and run regression tests
python3 scripts/generate_figures.py --out-dir paper/figures
python3 scripts/generate_blueprint.py --out-dir blueprint
python3 scripts/check_paper_parity.py
python3 tests/test_conv_mesh_formal_parity.py -v
```

## Repository Map

- **Lean 4 Proofs (`lean4/`):** Standalone zero-Mathlib `ConvMeshSpec` Lean 4 `v4.30.0` proofs (`FencingAndOCC.lean`, `HierarchicalSlotsAndHealth.lean`, `MergeQueueAndDelegation.lean`, `NatsRefinement.lean`, `MailboxCacheAndTrust.lean`, `CoupledProductAutomaton.lean`, `TraceMonitor.lean`, `Witnesses.lean`, and `AxiomCheck.lean`) plus `TraceMonitorMain.lean` (`lake build trace_monitor`).
- **Z3, Cross-OS & Monitor Diagnostics (`diagnostics/`):** 29-audit Z3 cross-check script (`z3_smt_crosscheck.py`, `87` queries, `k=4` BMC) plus committed `z3_crosscheck_report.json`, `bench_report.json` (Windows), `bench_report_linux.json` (Linux + live NATS Axis 2e), and `trace_monitor_report.json`.
- **Verification Scripts (`scripts/`):** Vector figure generator (`generate_figures.py`), static HTML5/SVG blueprint generator (`generate_blueprint.py`), hostile axiom injection & mutation-kill runner (`run_axiom_negative_tests.py`), and read-only paper parity checker (`check_paper_parity.py`).
- **Static Proof Blueprint (`blueprint/`):** Self-contained, zero-CDN `index.html` and `dependency_graph.svg` covering all 40 verified declarations.
- **Regression Tests (`tests/`):** Regression suite (`test_conv_mesh_formal_parity.py`) covering parity negative mutations, `-O` execution safety, blueprint/figure regeneration, and third-party quarantine checks.
- **Paper Sources (`paper/`):** LaTeX source (`main.tex`), `43` verified BibTeX entries (`references.bib`), `.latexmkrc`, and vector figures (`figures/fig0..fig4.pdf`).
- **Theorem Guide (`PROOF_WALKTHROUGH.md`):** Plain-English and module-by-module guide to every proven theorem and key reference.
- **Security Policy (`SECURITY.md`) & Archival Metadata (`.zenodo.json`, `CITATION.cff`):** Vulnerability disclosure policy, citation metadata, and SPDX Apache-2.0 `LICENSE`.
