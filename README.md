# conv-mesh: Zero-PyPI Concurrency Control with a Mechanized Protocol Core and Trace-Validated Runtime for Multi-Agent Coding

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
- **Proof Size:** 8 domain modules (`7,516` domain lines of code, LOC) plus `AxiomCheck.lean` (`178` LOC), totaling `7,694` combined LOC (alongside `328` LOC in `TraceMonitorMain.lean` compiled to the native `trace_monitor` executable with zero `partial`/`unsafe`). It certifies `40` primary declarations (`23` core state-machine/refinement/liveness theorems, `12` guard-specification propositions, and `5` constructive witnesses) within `135` source theorems (`190` definitions/abbreviations, `70` structures/inductives; all compiler-generated constants audited exhaustively via `AxiomCheck.lean`) with zero `sorry`, zero custom axioms, zero `unsafe`/`@[implemented_by]`/`@[extern]` overrides, `12/12` hostile injections rejected plus a Lean `claim_drain` guard-removal mutation-kill, and `-DwarningAsError=true`.
- **Independent Cross-Checks & Cross-OS Benchmarks:** `29/29` manually authored independent tri-query Z3 `5.1.0` Satisfiability Modulo Theories (SMT) audits (`87` solver queries, up to `k=4` bounded model checking: safety refutation, reachable witness, and guard-removal counterexample), replicated clean-room `v1.2.2` benchmarks across Windows AMD64 (`bench_report.json`: `64.843 ms` RO `-I -S -O` / `64.520 ms` RO `-I -S` / `106.764 ms` RW / `70.529 ms` default / `0.532 ms` in-proc; `0` split-brain matching OS `msvcrt.locking` `9.631..95.238 ms` vs `570` lost updates on a saturated unguarded control across `N=2..32`, 10 waves/$N$; `n=20` stale-PID reap `1.739 ms`; `12/12` disjoint merges in `1,837.629 ms` avg; `95.0%` quiet turns / `96.71%` byte cut; `8/8` deterministic fault-injection quarantine vs `0/8` control) and Ubuntu 24.04 Linux + loopback NATS JetStream Axis 2e (`bench_report_linux.json`: `25.110 ms` RO `-I -S` / `27.543 ms` default / `98.771 ms` RO `-I -S -O` / `0.154 ms` in-proc; OS `fcntl.flock` `7.607..72.937 ms`; `0.700 ms` reap; `12/12` merges in `425.130 ms` avg; NATS slot `7.242 ms`, write-ahead taint `47.150 ms` with `20/20` parent-clear rejections, `10x4` OCC `8.754 ms` with `0` split-brain), live Lean 4 `trace_monitor` validation (`trace_monitor_report.json`: `32/32` Windows + `32/32` Linux/NATS steps across `16` live DB/KV/Git `EXPECT_STATE` checkpoints safe; `3/3` tampered traces rejected with `STEP_GUARD_VIOLATION` and `STATE_MISMATCH`), `5` vector PDF figures, a static `40`-node HTML5/SVG proof blueprint, and an acyclic parity checker.

## Quick Verification Commands

Run these steps from this folder to re-verify the proofs, `trace_monitor` binary, negative injections, solver checks, figures, blueprint, and paper parity from scratch:

```bash
# 1. Compile zero-Mathlib Lean 4 ConvMeshSpec, trace_monitor, axiom audit & 12x hostile injections + mutation-kill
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
- **Paper Sources (`paper/`):** LaTeX source (`main.tex`), `76` verified BibTeX entries (`references.bib`), `.latexmkrc`, and vector figures (`figures/fig0..fig4.pdf`).
- **Theorem Guide (`PROOF_WALKTHROUGH.md`):** Plain-English and module-by-module guide to every proven theorem and key reference.
- **Security Policy (`SECURITY.md`) & Archival Metadata (`.zenodo.json`, `CITATION.cff`):** Vulnerability disclosure policy, citation metadata, and SPDX Apache-2.0 `LICENSE`.
