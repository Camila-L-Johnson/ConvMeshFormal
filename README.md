# conv-mesh: Formally Verified, Zero-Dependency Concurrency Control for Multi-Agent Coding

[![Verify ConvMeshSpec, Z3, Figures, Blueprint & PDF](https://github.com/Camila-L-Johnson/ConvMeshFormal/actions/workflows/verify.yml/badge.svg)](https://github.com/Camila-L-Johnson/ConvMeshFormal/actions/workflows/verify.yml)

## What Is This?

When you run two or more AI coding agents at the same time on one local repository---such as Antigravity, Claude Code, Cursor, or Codex CLI---they share the same files and hardware. Without a local safety layer, those agents can overwrite each other's lockfiles, clash on Git merges, crash each other's GPU jobs, and break prompt caches.

This repository holds the paper and standalone **Lean 4 (`v4.30.0`)** formal proof suite (`ConvMeshSpec`) for **[`conv-mesh` `v1.2.0`](https://github.com/Camila-L-Johnson/ConvMesh)**. Every core safety rule is machine-checked in pure Lean 4 with **zero Mathlib downloads** (building in under 5 seconds on a laptop) and cross-checked with Z3.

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
- **Proof Size:** 6 domain modules (`2,536` domain lines of code, LOC) plus `AxiomCheck.lean` (`153` LOC), totaling `2,689` combined LOC. It certifies `23` primary declarations within `45` source theorems (`97` definitions/abbreviations and `37` structures/inductives, audited exhaustively via `AxiomCheck.lean`) with zero `sorry`, zero custom axioms, `9/9` hostile injections rejected plus a Lean `claim_drain` guard-removal mutation-kill, and `-DwarningAsError=true`.
- **Independent Cross-Checks:** `19/19` theorem-level dual-query Z3 `5.1.0` Satisfiability Modulo Theories (SMT) audits (57 solver queries, up to `k=4` bounded model checking: safety refutation, reachable witness, and guard-removal counterexample), `4`-axis clean-room benchmarks (`bench_report.json`, `n=200` interleaved `-I -S -O`: `58.751 ms` RO / `108.934 ms` RW median, `0.705 ms` in-proc median, `0` split-brain across `10` spawned waves/N @ `N=2..32` vs `570` unguarded lost updates, `12/12` multi-process `wait+merge` commits in `1,942.204 ms` avg, `95.0%` quiet turns / `96.71%` byte cut, `8/8` GPU fault containment vs `0/8` control), `5` vector PDF figures, a static 23-node HTML5/SVG proof blueprint, and an acyclic parity checker.

## Quick Verification Commands

Run these steps from this folder to re-verify the proofs, negative injections, solver checks, figures, blueprint, and paper parity from scratch:

```bash
# 1. Compile zero-Mathlib Lean 4 ConvMeshSpec, axiom audit & 9x hostile injections + mutation-kill
cd lean4 && lake build && lake env lean -DwarningAsError=true ConvMeshSpec/AxiomCheck.lean
cd .. && python3 scripts/run_axiom_negative_tests.py

# 2. Run 19-audit Z3 dual-query cross-checks (normal Python and -O)
python3 diagnostics/z3_smt_crosscheck.py --no-write
python3 -O diagnostics/z3_smt_crosscheck.py --no-write

# 3. Regenerate vector figures + blueprint, verify paper parity, and run regression tests
python3 scripts/generate_figures.py --out-dir paper/figures
python3 scripts/generate_blueprint.py --out-dir blueprint
python3 scripts/check_paper_parity.py
python3 tests/test_conv_mesh_formal_parity.py -v
```

## Repository Map

- **Lean 4 Proofs (`lean4/`):** Standalone zero-Mathlib `ConvMeshSpec` Lean 4 `v4.30.0` proofs (`FencingAndOCC.lean`, `HierarchicalSlotsAndHealth.lean`, `MergeQueueAndDelegation.lean`, `NatsRefinement.lean`, `MailboxCacheAndTrust.lean`, `Witnesses.lean`, and `AxiomCheck.lean`).
- **Z3 Diagnostics (`diagnostics/`):** 19-audit Z3 cross-check script (`z3_smt_crosscheck.py`, `57` queries, `k=4` BMC) plus committed `z3_crosscheck_report.json` and `bench_report.json` reports.
- **Verification Scripts (`scripts/`):** Vector figure generator (`generate_figures.py`), static HTML5/SVG blueprint generator (`generate_blueprint.py`), hostile axiom injection & mutation-kill runner (`run_axiom_negative_tests.py`), and read-only paper parity checker (`check_paper_parity.py`).
- **Static Proof Blueprint (`blueprint/`):** Self-contained, zero-CDN `index.html` and `dependency_graph.svg` covering all 23 verified declarations.
- **Regression Tests (`tests/`):** Regression suite (`test_conv_mesh_formal_parity.py`) covering parity negative mutations, `-O` execution safety, blueprint/figure regeneration, and third-party quarantine checks.
- **Paper Sources (`paper/`):** LaTeX source (`main.tex`), `38` primary-source-verified BibTeX entries (`references.bib`), `.latexmkrc`, and vector figures (`figures/fig0..fig4.pdf`).
- **Theorem Guide (`PROOF_WALKTHROUGH.md`):** Plain-English and module-by-module guide to every proven theorem and key reference.
- **Security Policy (`SECURITY.md`) & Archival Metadata (`.zenodo.json`, `CITATION.cff`):** Vulnerability disclosure policy, citation metadata, and SPDX Apache-2.0 `LICENSE`.
