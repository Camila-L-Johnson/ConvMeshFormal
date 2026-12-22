#!/usr/bin/env python3
"""Pure-stdlib regression and negative-mutation tests for ConvMeshSpec (`conv-mesh`)."""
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
    tmp_root = Path(td) / "conv_mesh_formal"
    shutil.copytree(ROOT, tmp_root, ignore=shutil.ignore_patterns(".lake", "__pycache__", ".git"))
    return tmp_root


class TestConvMeshFormalParityAndHardening(unittest.TestCase):
    def test_live_parity_clean_pass(self) -> None:
        res = cpp.check_parity(ROOT)
        self.assertTrue(res["ok"], f"Live parity failed: {res['errors']}")
        self.assertEqual(res["audited_decls_count"], 40)
        self.assertEqual(res["source_thms_count"], 135)
        self.assertEqual(res["domain_lean_loc"], 7516)
        self.assertEqual(res["axiom_check_loc"], 178)
        self.assertEqual(res["combined_lean_loc"], 7694)
        neg_txt = (ROOT / "scripts" / "run_axiom_negative_tests.py").read_text(encoding="utf-8")
        for vec in ("unsafe_def", "impl_by_def", "extern_def"):
            self.assertIn(vec, neg_txt)
        self.assertEqual(res["trace_monitor_main_loc"], 328)
        self.assertEqual(res["z3_audits"], 29)
        self.assertEqual(res["bib_entries"], res["cited_entries"])
        self.assertEqual(len(res["figures_verified"]), 5)
        self.assertTrue(res["blueprint_verified"])
        self.assertTrue(res["linux_bench_verified"])
        self.assertTrue(res["trace_monitor_verified"])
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
        with tempfile.TemporaryDirectory(prefix="cmf_mut_") as td:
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
        with tempfile.TemporaryDirectory(prefix="cmf_loc_") as td:
            tmp_root = _copy_release_tree(td)
            tex_p = tmp_root / "paper" / "main.tex"
            txt = tex_p.read_text(encoding="utf-8")
            mutated = txt.replace(r"\code{FencingAndOCC.lean} & 699 &", r"\code{FencingAndOCC.lean} & 999 &")
            self.assertNotEqual(txt, mutated)
            tex_p.write_text(mutated, encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("Table tab:rosetta row mismatch" in e for e in res["errors"]))

    def test_negative_mutation_forbidden_lean_token_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_forb_") as td:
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
        with tempfile.TemporaryDirectory(prefix="cmf_bp_") as td:
            tmp_root = _copy_release_tree(td)
            (tmp_root / "blueprint" / "dependency_graph.svg").unlink()
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("blueprint" in e.lower() for e in res["errors"]))

    def test_negative_mutation_unbalanced_blueprint_sig_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_bpsig_") as td:
            tmp_root = _copy_release_tree(td)
            bp_html = tmp_root / "blueprint" / "index.html"
            txt = bp_html.read_text(encoding="utf-8")
            mutated = txt.replace('<pre class="sig"><code>', '<pre class="sig"><code>(', 1)
            self.assertNotEqual(txt, mutated)
            bp_html.write_text(mutated, encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("Unbalanced" in e for e in res["errors"]))

    def test_negative_mutation_svg_pill_overflow_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_svg_") as td:
            tmp_root = _copy_release_tree(td)
            bp_svg = tmp_root / "blueprint" / "dependency_graph.svg"
            txt = bp_svg.read_text(encoding="utf-8")
            mutated = txt.replace('width="259.0"', 'width="120.0"', 1)
            self.assertNotEqual(txt, mutated)
            bp_svg.write_text(mutated, encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("SVG pill text overflow" in e for e in res["errors"]))

    def test_negative_mutation_bib_missing_eprint_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_bib_") as td:
            tmp_root = _copy_release_tree(td)
            bib_p = tmp_root / "paper" / "references.bib"
            txt = bib_p.read_text(encoding="utf-8")
            mutated = txt.replace("  eprint        = {2606.15376},\n", "")
            self.assertNotEqual(txt, mutated)
            bib_p.write_text(mutated, encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("missing eprint" in e for e in res["errors"]))

    def test_negative_mutation_corrupted_license_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_lic_") as td:
            tmp_root = _copy_release_tree(td)
            lic_p = tmp_root / "LICENSE"
            lic_p.write_text(lic_p.read_text(encoding="utf-8") + "\nExtra line\n", encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("LICENSE SHA-256 mismatch" in e for e in res["errors"]))

    def test_negative_mutation_stale_lean_banner_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_ver_") as td:
            tmp_root = _copy_release_tree(td)
            barrel_p = tmp_root / "lean4" / "ConvMeshSpec.lean"
            barrel_p.write_text(barrel_p.read_text(encoding="utf-8").replace("v1.3.0", "v1.2.0"), encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("ConvMeshSpec.lean version banner" in e for e in res["errors"]))

    def test_cross_repo_conv_mesh_root_parity_and_mismatch_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_xrepo_") as td:
            cm_ok = Path(td) / "ConvMesh"
            (cm_ok / "src" / "conv_mesh").mkdir(parents=True)
            (cm_ok / "plugin_bundle").mkdir(parents=True)
            (cm_ok / "benchmarks").mkdir(parents=True)
            (cm_ok / "pyproject.toml").write_text('[project]\nname = "conv-mesh"\nversion = "1.2.2"\n', encoding="utf-8")
            (cm_ok / "src" / "conv_mesh" / "__init__.py").write_text('__version__ = "1.2.2"\n', encoding="utf-8")
            (cm_ok / "plugin_bundle" / "plugin.json").write_text('{"version": "1.2.2"}\n', encoding="utf-8")
            (cm_ok / "benchmarks" / "run_benchmarks.py").write_text("# bench\n", encoding="utf-8")
            res_ok = cpp.check_parity(ROOT, conv_mesh_root=cm_ok)
            self.assertTrue(res_ok["ok"], res_ok["errors"])
            self.assertTrue(res_ok["conv_mesh_cross_repo_verified"])

            (cm_ok / "pyproject.toml").write_text('[project]\nname = "conv-mesh"\nversion = "1.2.1"\n', encoding="utf-8")
            res_bad = cpp.check_parity(ROOT, conv_mesh_root=cm_ok)
            self.assertFalse(res_bad["ok"])
            self.assertTrue(any("Cross-repo version mismatch" in e for e in res_bad["errors"]))

    def test_negative_mutation_z3_tri_query_failure_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_z3_") as td:
            tmp_root = _copy_release_tree(td)
            z3_p = tmp_root / "diagnostics" / "z3_crosscheck_report.json"
            rep = json.loads(z3_p.read_text(encoding="utf-8"))
            rep["audits"][0]["guard_removal_cex"] = "unsat"
            z3_p.write_text(json.dumps(rep, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("failed tri-query check" in e for e in res["errors"]))

    def test_negative_mutation_quarantine_pdf_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_quar_") as td:
            tmp_root = _copy_release_tree(td)
            (tmp_root / "ref-1.pdf").write_bytes(b"%PDF-1.4\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("Quarantine violation" in e for e in res["errors"]))

    def test_negative_mutation_trace_monitor_tamper_failure_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_tm_") as td:
            tmp_root = _copy_release_tree(td)
            tm_p = tmp_root / "diagnostics" / "trace_monitor_report.json"
            rep = json.loads(tm_p.read_text(encoding="utf-8"))
            rep["negative_tamper_checks"][0]["ok"] = True
            tm_p.write_text(json.dumps(rep, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("negative tamper check" in e for e in res["errors"]))

    def test_negative_mutation_linux_nats_split_brain_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_ln_") as td:
            tmp_root = _copy_release_tree(td)
            lb_p = tmp_root / "diagnostics" / "bench_report_linux.json"
            rep = json.loads(lb_p.read_text(encoding="utf-8"))
            rep["axis2e_nats_jetstream"]["occ_split_brain_events"] = 1
            lb_p.write_text(json.dumps(rep, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
            res = cpp.check_parity(tmp_root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("occ_split_brain_events" in e for e in res["errors"]))

    def test_figure_and_blueprint_generation_isolated_out_dir(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cmf_gen_") as td:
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
