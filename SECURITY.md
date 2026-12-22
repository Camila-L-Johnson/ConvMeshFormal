# Security Policy

## Scope

`ConvMeshFormal` hosts the zero-Mathlib Lean 4 (`v4.30.0`) formal specification
(`ConvMeshSpec` `v1.3.0`), 29 tri-query Z3 cross-checks, benchmark diagnostics,
static proof blueprint, and companion manuscript for
[`conv-mesh`](https://github.com/Camila-L-Johnson/ConvMesh) (`v1.2.2`).

## Trust & Verification Boundary

- **Zero Outbound Telemetry:** All verification scripts (`check_paper_parity.py`,
  `z3_smt_crosscheck.py`, `generate_blueprint.py`, `generate_figures.py`)
  operate strictly on local repository files with zero network egress.
- **No Unaudited Axioms:** `ConvMeshSpec/AxiomCheck.lean` fails closed on any
  custom axiom, `sorry`, `opaque`, `native_decide`, `unsafe`,
  `@[implemented_by]`, `@[extern]`, or unlisted primary declaration (gated by
  12 automated hostile-injection tests plus a `claim_drain` mutation-kill check
  in `scripts/run_axiom_negative_tests.py`).
- **Two-Tier Trust Pinning:** Theorem 11a (`MailboxCacheAndTrust.lean`) models
  the SHA-256 repository trust boundary; Theorem 11b models zero-code
  diagnostic scrubbing (`conv-mesh-diag/v1`).

## Reporting a Vulnerability

If you discover a soundness gap in `ConvMeshSpec`, an axiom-audit bypass in
`AxiomCheck.lean`, a parity-check evasion, or a security issue in the companion
`conv-mesh` runtime:

- For security vulnerabilities in `ConvMeshFormal`, please open a private
  security advisory via GitHub Private Vulnerability Reporting:
  <https://github.com/Camila-L-Johnson/ConvMeshFormal/security/advisories/new>
- For runtime vulnerabilities in `conv-mesh`, please report privately at:
  <https://github.com/Camila-L-Johnson/ConvMesh/security/advisories/new>
- For public proof questions, reproducible artifact issues, or citation
  corrections, please open an issue at:
  <https://github.com/Camila-L-Johnson/ConvMeshFormal/issues>
