#!/usr/bin/env python3
"""
scripts/check_paper_parity.py
=============================
Acyclic pure-stdlib paper-to-artifact parity verifier for Paper 3 (`conv-mesh`).

Reads ONLY source artifacts (`lean4/`, `diagnostics/*.json`, `scripts/*.py`,
`blueprint/*`, `paper/main.tex`, `paper/references.bib`, `paper/figures/*.pdf`,
`README.md`, `PROOF_WALKTHROUGH.md`, `CITATION.cff`, `LICENSE`) with ZERO
dependency on compiled LaTeX `.aux` or `.pdf` files and ZERO disk writes
(safe on read-only mounts and under `python -O`).
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

DOMAIN_MODULES = [
    "FencingAndOCC.lean",
    "HierarchicalSlotsAndHealth.lean",
    "MergeQueueAndDelegation.lean",
    "MailboxCacheAndTrust.lean",
    "Witnesses.lean",
]

EXPECTED_FIGURES = [
    "fig0_architecture_dag.pdf",
    "fig1_hook_startup_latency.pdf",
    "fig2_occ_scaling_contention.pdf",
    "fig3_kv_cache_preservation.pdf",
    "fig4_fault_containment.pdf",
]

FORBIDDEN_LEAN_TOKEN_RE = re.compile(
    r"\b(sorry|admit|axiom|opaque|native_decide|implemented_by|extern|unsafe|partial)\b"
)

OPSEC_RE = re.compile(
    r"(?:c:/users/|c:\\users\\|/mnt/c/users/|/home/[a-z0-9_.-]+/|/users/[a-z0-9_.-]+/|EXP-0\d\d|\btb_[a-z0-9_]+)",
    re.I,
)


def strip_lean_comments(src: str) -> str:
    """Strip nested /- ... -/ block comments and -- line comments, preserving strings and char literals."""
    out: List[str] = []
    i, n, depth, in_str, in_chr = 0, len(src), 0, False, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if in_chr:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == "'":
                in_chr = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'" and i + 2 < n and (
            src[i + 2] == "'" or (src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'")
        ):
            in_chr = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_tex_comments(tex: str) -> str:
    cleaned: List[str] = []
    for ln in tex.splitlines():
        cut = len(ln)
        for m in re.finditer(r"%", ln):
            pos = m.start()
            bs = 0
            j = pos - 1
            while j >= 0 and ln[j] == "\\":
                bs += 1
                j -= 1
            if bs % 2 == 0:
                cut = pos
                break
        cleaned.append(ln[:cut])
    return "\n".join(cleaned)


def count_latex_prose_words(snippet: str) -> int:
    """Count prose words while preserving braced text inside LaTeX formatting commands."""
    s = snippet
    # Expand known custom paper macros before stripping commands
    s = s.replace(r"\cmesh{}", "conv-mesh").replace(r"\cmspec{}", "ConvMeshSpec")
    s = s.replace(r"\_", "_").replace(r"\%", "%").replace(r"\,", " ")
    # Unwrap formatting commands while preserving their braced text
    for _ in range(4):
        s = re.sub(r"\\(?:texttt|textsc|textbf|emph|code|leanid|text|mathrm)\{([^{}]*)\}", r"\1", s)
    # Remove remaining standalone LaTeX commands without deleting following prose
    s = re.sub(r"\\[A-Za-z]+\*?(?:\[[^\]]*\])?", " ", s)
    s = re.sub(r"[${}]", " ", s)
    return len(re.findall(r"[A-Za-z0-9]+(?:[-'./][A-Za-z0-9]+)*", s))


def parse_audited_decls(axiom_path: Path) -> Tuple[List[str], List[str]]:
    errors: List[str] = []
    clean = strip_lean_comments(axiom_path.read_text(encoding="utf-8"))
    m_ax = re.search(r"def\s+allowedAxioms\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", clean, re.S)
    if not m_ax:
        errors.append("Missing allowedAxioms in AxiomCheck.lean")
    else:
        allowed = re.findall(r"``([A-Za-z0-9_.]+)", m_ax.group(1))
        if allowed != ["propext", "Classical.choice", "Quot.sound"]:
            errors.append(f"Unexpected allowedAxioms: {allowed}")
    if "#verify_standard_axioms" not in clean:
        errors.append("Missing active #verify_standard_axioms invocation")
    m_decls = re.search(r"def\s+auditedDecls\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", clean, re.S)
    if not m_decls:
        errors.append("Missing auditedDecls list in AxiomCheck.lean")
        return [], errors
    decls = [d.split(".", 1)[1] for d in re.findall(r"`(ConvMeshSpec\.[A-Za-z0-9_]+)", m_decls.group(1))]
    if len(decls) != len(set(decls)):
        errors.append("Duplicate entry in auditedDecls")
    return decls, errors


def check_table_rosetta_rows(tex_clean: str, module_loc: Dict[str, int], domain_loc: int, combined_loc: int) -> List[str]:
    errs: List[str] = []
    m_tab = re.search(r"\\label\{tab:rosetta\}.*?\\end\{tabular\}", tex_clean, re.S)
    if not m_tab:
        return ["Could not locate Table tab:rosetta in main.tex"]
    tab = m_tab.group(0)
    for mod, loc_val in module_loc.items():
        pat = re.compile(rf"\\code\{{{re.escape(mod)}\}}\s*&\s*{loc_val}\s*&")
        if not pat.search(tab):
            errs.append(f"Table tab:rosetta row mismatch for {mod}: expected LOC {loc_val}")
    tot_pat = re.compile(rf"\\textbf\{{{re.escape(f'{domain_loc:,}')}\s*/\s*{re.escape(f'{combined_loc:,}')}\}}")
    if not tot_pat.search(tab):
        errs.append(f"Table tab:rosetta total mismatch: expected '{domain_loc:,} / {combined_loc:,}'")
    return errs


def check_parity(root: Path) -> Dict[str, Any]:
    errors: List[str] = []
    lean_dir = root / "lean4" / "ConvMeshSpec"
    tex_path = root / "paper" / "main.tex"
    bib_path = root / "paper" / "references.bib"
    bench_path = root / "diagnostics" / "bench_report.json"
    z3_path = root / "diagnostics" / "z3_crosscheck_report.json"
    fig_dir = root / "paper" / "figures"
    bp_dir = root / "blueprint"

    # 1. Lean 4 audited declarations, exact LOC, and forbidden escape-hatch scan
    audited, ax_errs = parse_audited_decls(lean_dir / "AxiomCheck.lean")
    errors.extend(ax_errs)

    module_loc: Dict[str, int] = {}
    source_thms = 0
    for mod in DOMAIN_MODULES:
        p = lean_dir / mod
        if not p.is_file():
            errors.append(f"Missing Lean module: {mod}")
            continue
        raw = p.read_text(encoding="utf-8")
        module_loc[mod] = len(raw.splitlines())
        clean = strip_lean_comments(raw)
        source_thms += len(re.findall(r"^(?:private\s+)?theorem\s+", clean, re.M))
        m_forb = FORBIDDEN_LEAN_TOKEN_RE.search(clean)
        if m_forb:
            errors.append(f"Forbidden Lean token '{m_forb.group(1)}' in {mod}")

    domain_loc = sum(module_loc.values())
    axiom_loc = len((lean_dir / "AxiomCheck.lean").read_text(encoding="utf-8").splitlines())
    combined_loc = domain_loc + axiom_loc

    # 2. Bijective Lean <-> main.tex declaration check
    tex_raw = tex_path.read_text(encoding="utf-8")
    tex_clean = strip_tex_comments(tex_raw)
    tex_decls_raw = re.findall(r"\\leanid\{([^}]+)\}", tex_clean)
    tex_decls = {d.replace(r"\_", "_") for d in tex_decls_raw}
    audited_set = set(audited)
    missing_in_tex = sorted(audited_set - tex_decls)
    extra_in_tex = sorted(tex_decls - audited_set)
    if missing_in_tex:
        errors.append(f"Lean declarations missing in main.tex: {missing_in_tex}")
    if extra_in_tex:
        errors.append(f"main.tex \\leanid declarations not in AxiomCheck.lean: {extra_in_tex}")

    # 3. Row-by-row Table tab:rosetta LOC & accurate abstract word count
    errors.extend(check_table_rosetta_rows(tex_clean, module_loc, domain_loc, combined_loc))

    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\medskip", tex_clean, re.S)
    if not m_abs:
        errors.append("Could not locate abstract block in main.tex")
        abs_words = 0
    else:
        abs_words = count_latex_prose_words(m_abs.group(1))
        if abs_words > 240:
            errors.append(f"Abstract exceeds 240 words: {abs_words}")

    # 4. BibTeX completeness, 1:1 citation coverage, and @misc howpublished check
    bib_raw = bib_path.read_text(encoding="utf-8")
    bib_keys = set(re.findall(r"@\w+\{([^,\s]+)\s*,", bib_raw))
    cited_keys: Set[str] = set()
    for grp in re.findall(r"\\cite[a-z]*\*?(?:\[[^\]]*\])*\{([^}]+)\}", tex_clean):
        for k in grp.split(","):
            kk = k.strip()
            if kk:
                cited_keys.add(kk)
    if bib_keys - cited_keys:
        errors.append(f"Uncited BibTeX keys: {sorted(bib_keys - cited_keys)}")
    if cited_keys - bib_keys:
        errors.append(f"Undefined citations in main.tex: {sorted(cited_keys - bib_keys)}")
    for m_entry in re.finditer(r"@misc\{([^,\s]+)\s*,([^@]*)\}", bib_raw, re.S):
        ekey, ebody = m_entry.group(1), m_entry.group(2)
        if not re.search(r"\bhowpublished\s*=", ebody, re.I):
            errors.append(f"BibTeX @misc entry '{ekey}' missing howpublished field")

    # 5. Committed benchmark & full 12-audit Z3 report parity
    bench = json.loads(bench_path.read_text(encoding="utf-8"))
    z3_rep = json.loads(z3_path.read_text(encoding="utf-8"))
    if not bench.get("ok"):
        errors.append("bench_report.json ok != true")
    if not z3_rep.get("ok"):
        errors.append("z3_crosscheck_report.json ok != true")
    z3_audits = z3_rep.get("audits", [])
    if int(z3_rep.get("audit_count", 0)) != 12 or len(z3_audits) != 12:
        errors.append(f"Expected 12 Z3 audits, found {len(z3_audits)}")
    z3_covered_thms: Set[str] = set()
    for rec in z3_audits:
        if (
            rec.get("safety_check") != "unsat"
            or rec.get("witness_check") != "sat"
            or rec.get("guard_removal_cex") != "sat"
            or not rec.get("ok")
        ):
            errors.append(f"Z3 audit '{rec.get('audit')}' failed tri-query check")
        for tname in rec.get("theorems", []):
            z3_covered_thms.add(str(tname))
    expected_domain_thms = {d for d in audited if d.startswith("thm")}
    if expected_domain_thms - z3_covered_thms:
        errors.append(f"Domain theorems missing from Z3 report: {sorted(expected_domain_thms - z3_covered_thms)}")

    a2 = bench["axis2_concurrency_scaling"]
    a3 = bench["axis3_kv_cache_preservation"]
    a4 = bench["axis4_fault_containment"]
    for needle in (
        f"{bench['axis1_hook_startup']['profile_a_s_o_ms']['p50']:.3f}",
        f"{a2['total_unguarded_lost_updates']}",
        f"{a3['conv_mesh']['prefix_preserved_turns_pct']:.1f}",
        f"{a3['context_byte_reduction_pct']:.2f}",
        f"{a4['blocked_while_tainted']}/{a4['subsequent_workers_tested']}",
    ):
        if needle not in tex_clean:
            errors.append(f"Benchmark value '{needle}' missing from main.tex")

    # 6. Figures presence + LaTeX inclusion
    figs_ok: List[str] = []
    for fname in EXPECTED_FIGURES:
        fp = fig_dir / fname
        if not fp.is_file() or fp.stat().st_size < 2000:
            errors.append(f"Missing or undersized figure: {fname}")
        else:
            figs_ok.append(fname)
        if f"figures/{fname}" not in tex_clean:
            errors.append(f"Figure not included in main.tex: figures/{fname}")

    # 7. Static HTML5 + SVG proof blueprint presence & 14-node coverage
    bp_html = bp_dir / "index.html"
    bp_svg = bp_dir / "dependency_graph.svg"
    if not bp_html.is_file() or not bp_svg.is_file():
        errors.append("Missing static proof blueprint artifacts (blueprint/index.html or dependency_graph.svg)")
    else:
        html_txt = bp_html.read_text(encoding="utf-8")
        svg_txt = bp_svg.read_text(encoding="utf-8")
        if re.search(r"https?://(?:cdn|unpkg|cdnjs|fonts\.googleapis)", html_txt, re.I):
            errors.append("External CDN URL detected in blueprint/index.html")
        for decl in audited:
            if f'id="node-{decl}"' not in html_txt:
                errors.append(f"Declaration '{decl}' missing from blueprint/index.html")
            if f'data-node="{decl}"' not in svg_txt:
                errors.append(f"Declaration '{decl}' missing from blueprint/dependency_graph.svg")

    # 8. Cross-document metadata parity (README.md, PROOF_WALKTHROUGH.md, CITATION.cff)
    doc_expect = {
        "README.md": ["v1.1.1", f"{domain_loc:,}", f"{combined_loc:,}", f"{axiom_loc}", f"{source_thms}", "12/12", "7/7"],
        "PROOF_WALKTHROUGH.md": ["v1.1.1", f"{domain_loc:,}", f"{combined_loc:,}", f"{axiom_loc}", "12/12", "403", "348", "240", "321", "186"],
        "CITATION.cff": ['version: "1.1.1"', f"{domain_loc:,}", f"{combined_loc:,}", "12 dual-query Z3"],
    }
    for doc_name, needles in doc_expect.items():
        dp = root / doc_name
        if not dp.is_file():
            errors.append(f"Missing required root file: {doc_name}")
            continue
        txt = dp.read_text(encoding="utf-8")
        for nd in needles:
            if nd not in txt:
                errors.append(f"Cross-doc parity miss: '{nd}' missing in {doc_name}")

    if not (root / "LICENSE").is_file():
        errors.append("Missing required root file: LICENSE")

    # 9. Universal LF + ASCII + OPSEC + quarantine check across all release text files
    text_exts = {".tex", ".bib", ".lean", ".py", ".md", ".cff", ".json", ".yml", ".yaml", ".txt", ".html", ".svg"}
    for p in root.rglob("*"):
        if ".lake" in p.parts or "__pycache__" in p.parts or ".git" in p.parts:
            continue
        if p.name == ".licenses" or p.name.endswith("_LICENSE.txt"):
            errors.append(f"Quarantine violation (license marker): {p.relative_to(root)}")
        if re.match(r"^ref-\d+\.pdf$", p.name):
            errors.append(f"Quarantine violation (third-party PDF): {p.relative_to(root)}")
        if not p.is_file():
            continue
        ext = p.suffix.lower()
        if ext in text_exts or p.name in ("LICENSE", ".latexmkrc"):
            raw_b = p.read_bytes()
            if b"\r\n" in raw_b:
                errors.append(f"CRLF detected in {p.relative_to(root)}")
            if ext not in (".lean",) and p.name != "LICENSE":
                if any(b > 127 for b in raw_b):
                    errors.append(f"Non-ASCII byte detected in {p.relative_to(root)}")
            if p.name != "check_paper_parity.py":
                txt = raw_b.decode("utf-8", errors="ignore")
                m_op = OPSEC_RE.search(txt)
                if m_op:
                    errors.append(f"OPSEC/internal-ID violation ('{m_op.group(0)}') in {p.relative_to(root)}")

    return {
        "ok": len(errors) == 0,
        "audited_decls_count": len(audited),
        "source_thms_count": source_thms,
        "domain_lean_loc": domain_loc,
        "axiom_check_loc": axiom_loc,
        "combined_lean_loc": combined_loc,
        "module_loc": module_loc,
        "abstract_words": abs_words,
        "z3_audits": len(z3_audits),
        "bib_entries": len(bib_keys),
        "cited_entries": len(cited_keys),
        "figures_verified": figs_ok,
        "blueprint_verified": bp_html.is_file() and bp_svg.is_file(),
        "errors": errors,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Paper 3 conv-mesh artifact parity.")
    parser.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    ns = parser.parse_args()
    res = check_parity(Path(ns.root).resolve())
    print(json.dumps(res, indent=2, allow_nan=False))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
