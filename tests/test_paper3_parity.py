#!/usr/bin/env python3
"""Pure-stdlib regression and negative-mutation tests for Paper 3 (`conv-mesh`)."""
from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import check_paper_parity as cpp  # noqa: E402


def _copy_release_tree(td: str) -> Path:
    tmp_root = Path(td) / "paper_conv_mesh"
    shutil.copytree(ROOT, tmp_root, ignore=shutil.ignore_patterns(".lake", "__pycache__", ".git"))
    return tmp_root


class TestPaper3ParityAndHardening(unittest.TestCase):
    def test_live_parity_clean_pass(self) -> None:
        res = cpp.check_parity(ROOT)
        self.assertTrue(res["ok"], f"Live parity failed: {res['errors']}")
        self.assertEqual(res["audited_decls_count"], 14)
        self.assertEqual(res["source_thms_count"], 26)
        self.assertEqual(res["z3_audits"], 12)
        self.assertEqual(res["bib_entries"], res["cited_entries"])
        self.assertEqual(len(res["figures_verified"]), 5)
        self.assertTrue(res["blueprint_verified"])
        self.assertLessEqual(res["abstract_words"], 240)

    def test_z3_and_parity_under_python_optimize(self) -> None:
        for script in (
            [sys.executable, "-O", str(ROOT / "diagnostics" / "z3_smt_crosscheck.py"), "--no-write"],
            [sys.executable, "-O", str(ROOT / "scripts" / "check_paper_parity.py")],
        ):
            proc = subprocess.run(script, capture_output=True, text=True, check=False)
            self.assertEqual(proc.returncode, 0, f"Failed under -O: {script}\n{proc.stderr}")
            data = json.loads(proc.stdout)
            self.assertTrue(data["ok"])

    def test_negative_mutation_missing_leanid_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="p3_mut_") as td:
            tmp_root = _copy_release_tree(td)
            tex_p = tmp_root / "paper" / "main.tex"
            txt = tex_p.read_text(encoding="utf-8")
            mutated = txt.replace(r"thm11b\_zero\_code\_ast\_scrub\_noninterference", "removed_decl")
            self.assertNotEqual(txt, mutated)
            tex_p.write_text(mutated, encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("missing in main.tex" in e for e in res["errors"]))

    def test_negative_mutation_table_rosetta_loc_mismatch(self) -> None:
        with tempfile.TemporaryDirectory(prefix="p3_loc_") as td:
            tmp_root = _copy_release_tree(td)
            tex_p = tmp_root / "paper" / "main.tex"
            txt = tex_p.read_text(encoding="utf-8")
            mutated = txt.replace(r"\code{FencingAndOCC.lean} & 403 &", r"\code{FencingAndOCC.lean} & 999 &")
            self.assertNotEqual(txt, mutated)
            tex_p.write_text(mutated, encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("Table tab:rosetta row mismatch" in e for e in res["errors"]))

    def test_negative_mutation_forbidden_lean_token_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="p3_forb_") as td:
            tmp_root = _copy_release_tree(td)
            lean_p = tmp_root / "lean4" / "ConvMeshSpec" / "Witnesses.lean"
            lean_p.write_text(
                lean_p.read_text(encoding="utf-8") + "\naxiom sneaked_in : False\n",
                encoding="utf-8",
                newline="\n",
            )
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("Forbidden Lean token 'axiom'" in e for e in res["errors"]))

    def test_negative_mutation_missing_blueprint_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="p3_bp_") as td:
            tmp_root = _copy_release_tree(td)
            (tmp_root / "blueprint" / "dependency_graph.svg").unlink()
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("blueprint" in e.lower() for e in res["errors"]))

    def test_negative_mutation_bib_missing_howpublished_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="p3_bib_") as td:
            tmp_root = _copy_release_tree(td)
            bib_p = tmp_root / "paper" / "references.bib"
            txt = bib_p.read_text(encoding="utf-8")
            mutated = txt.replace("  howpublished  = {arXiv:2606.15376 [cs.DC]},\n", "")
            self.assertNotEqual(txt, mutated)
            bib_p.write_text(mutated, encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("missing howpublished" in e for e in res["errors"]))

    def test_negative_mutation_z3_tri_query_failure_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="p3_z3_") as td:
            tmp_root = _copy_release_tree(td)
            z3_p = tmp_root / "diagnostics" / "z3_crosscheck_report.json"
            rep = json.loads(z3_p.read_text(encoding="utf-8"))
            rep["audits"][0]["guard_removal_cex"] = "unsat"
            z3_p.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("failed tri-query check" in e for e in res["errors"]))

    def test_negative_mutation_quarantine_pdf_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="p3_quar_") as td:
            tmp_root = _copy_release_tree(td)
            (tmp_root / "ref-1.pdf").write_bytes(b"%PDF-1.4\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("Quarantine violation" in e for e in res["errors"]))

    def test_figure_and_blueprint_generation_isolated_out_dir(self) -> None:
        with tempfile.TemporaryDirectory(prefix="p3_gen_") as td:
            fig_out = Path(td) / "figs"
            bp_out = Path(td) / "bp"
            p_fig = subprocess.run(
                [sys.executable, "-O", str(ROOT / "scripts" / "generate_figures.py"), "--out-dir", str(fig_out)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_fig.returncode, 0, p_fig.stderr)
            for fname in cpp.EXPECTED_FIGURES:
                self.assertTrue((fig_out / fname).is_file())
            p_bp = subprocess.run(
                [sys.executable, "-O", str(ROOT / "scripts" / "generate_blueprint.py"), "--out-dir", str(bp_out)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_bp.returncode, 0, p_bp.stderr)
            self.assertTrue((bp_out / "index.html").is_file())
            self.assertTrue((bp_out / "dependency_graph.svg").is_file())


if __name__ == "__main__":
    unittest.main()
