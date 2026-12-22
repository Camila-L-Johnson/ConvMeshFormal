#!/usr/bin/env python3
"""
scripts/run_axiom_negative_tests.py
===================================
Automated 12-vector hostile-injection negative test suite for
`lean4/ConvMeshSpec/AxiomCheck.lean` plus a Lean 4 mutation-kill check
verifying that `drainAdmitted st = true` is load-bearing in
`TreeStep.claim_drain` (`HierarchicalSlotsAndHealth.lean`).

Feeds 12 distinct hostile Lean 4 snippets spliced cleanly at root scope right
before `#verify_standard_axioms` into `lake env lean -DwarningAsError=true --stdin`
and requires EVERY hostile injection to fail elaboration with the exact
expected `AUDIT FAILED:` diagnostic (never a syntax error).
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean4"
AXIOM_CHECK_PATH = LEAN_DIR / "ConvMeshSpec" / "AxiomCheck.lean"
HIERARCHICAL_PATH = LEAN_DIR / "ConvMeshSpec" / "HierarchicalSlotsAndHealth.lean"

# (vector_name, root_scope_lean_snippet, expected_audit_error_substring)
HOSTILE_VECTORS: List[Tuple[str, str, str]] = [
    (
        "priv_axiom",
        "namespace ConvMeshSpec\nprivate axiom rogue_priv_ax : False\nend ConvMeshSpec\n",
        "AUDIT FAILED: custom axiom",
    ),
    (
        "root_axiom",
        "axiom rogue_root_ax : False\n",
        "AUDIT FAILED: custom axiom",
    ),
    (
        "audit_ns_axiom",
        "namespace ConvMeshSpec.AxiomAudit\naxiom rogue_audit_ax : False\nend ConvMeshSpec.AxiomAudit\n",
        "AUDIT FAILED: custom axiom",
    ),
    (
        "native_def",
        "namespace ConvMeshSpec\ntheorem helper_native_sneak : 1 + 1 = 2 := by native_decide\nend ConvMeshSpec\n",
        "AUDIT FAILED: theorem/lemma",
    ),
    (
        "opaque_const",
        "namespace ConvMeshSpec\nopaque rogue_opaque : Nat := 0\nend ConvMeshSpec\n",
        "AUDIT FAILED: opaque constant",
    ),
    (
        "root_unlisted_thm",
        "namespace ConvMeshSpec\ntheorem thm99_unlisted : True := trivial\nend ConvMeshSpec\n",
        "AUDIT FAILED: primary theorem",
    ),
    (
        "priv_unlisted_thm",
        "namespace ConvMeshSpec\nprivate theorem thm99_private_unlisted : True := trivial\nend ConvMeshSpec\n",
        "AUDIT FAILED: primary theorem",
    ),
    (
        "aux_native_sneak",
        "theorem _aux_native : 1 + 1 = 2 := by native_decide\n",
        "AUDIT FAILED: custom axiom '_aux_native",
    ),
    (
        "aux_sorry_sneak",
        "theorem _aux_sorry : False := sorry\n",
        "AUDIT FAILED: theorem/lemma '_aux_sorry'",
    ),
    (
        "unsafe_def",
        "namespace ConvMeshSpec\nunsafe def rogue_unsafe : Nat := 0\nend ConvMeshSpec\n",
        "AUDIT FAILED: unsafe declaration",
    ),
    (
        "impl_by_def",
        "namespace ConvMeshSpec\ndef rogue_impl_target : Nat := 1\n@[implemented_by rogue_impl_target] def rogue_impl_by : Nat := 0\nend ConvMeshSpec\n",
        "AUDIT FAILED: @[implemented_by] override",
    ),
    (
        "extern_def",
        "namespace ConvMeshSpec\n@[extern \"rogue_c_fn\"] def rogue_extern : Nat := 0\nend ConvMeshSpec\n",
        "AUDIT FAILED: @[extern] override",
    ),
]


def run_claim_drain_mutation_kill() -> Dict[str, object]:
    """Verify dropping `(h_ok : drainAdmitted st = true)` from `TreeStep.claim_drain` breaks compilation."""
    src = HIERARCHICAL_PATH.read_text(encoding="utf-8")
    target = (
        "  | claim_drain (st : SlotTreeState)\n"
        "      (h_ok : drainAdmitted st = true) :\n"
        "      TreeStep cfg st .claimDrain"
    )
    replacement = (
        "  | claim_drain (st : SlotTreeState)\n"
        "      (h_ok : True) :\n"
        "      TreeStep cfg st .claimDrain"
    )
    if src.count(target) != 1:
        raise RuntimeError(f"Expected exactly 1 TreeStep.claim_drain guard anchor in {HIERARCHICAL_PATH}")
    mutated = src.replace(target, replacement, 1)
    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=str(LEAN_DIR),
        input=mutated,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    killed = proc.returncode != 0 and ("error:" in combined)
    return {
        "name": "claim_drain_drop_drainAdmitted_guard",
        "killed": killed,
        "returncode": proc.returncode,
        "excerpt": combined.strip()[:300],
    }


def run_negative_tests() -> Dict[str, object]:
    base_src = AXIOM_CHECK_PATH.read_text(encoding="utf-8")
    marker = "\n#verify_standard_axioms\n"
    if base_src.count(marker) != 1:
        raise RuntimeError(f"Expected exactly 1 standalone {marker!r} in {AXIOM_CHECK_PATH}")

    results: List[Dict[str, object]] = []
    all_ok = True
    for name, snippet, expected_substr in HOSTILE_VECTORS:
        splice = (
            "\nend ConvMeshSpec.AxiomAudit\n\n"
            + snippet
            + "\nnamespace ConvMeshSpec.AxiomAudit\n"
            + "#verify_standard_axioms\n"
        )
        injected = base_src.replace(marker, splice, 1)
        proc = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=str(LEAN_DIR),
            input=injected,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
            check=False,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        rejected = proc.returncode != 0 and expected_substr in combined
        if not rejected:
            all_ok = False
        results.append(
            {
                "vector": name,
                "rejected": rejected,
                "expected_substr": expected_substr,
                "returncode": proc.returncode,
                "excerpt": combined.strip()[:300],
            }
        )

    mutation_res = run_claim_drain_mutation_kill()
    mutation_ok = bool(mutation_res["killed"])

    return {
        "ok": all_ok and mutation_ok,
        "vectors_tested": len(HOSTILE_VECTORS),
        "vectors_rejected": sum(1 for r in results if r["rejected"]),
        "mutation_kill_passed": mutation_ok,
        "mutation_kill": mutation_res,
        "results": results,
    }


def main() -> int:
    report = run_negative_tests()
    print(json.dumps(report, indent=2, allow_nan=False))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
