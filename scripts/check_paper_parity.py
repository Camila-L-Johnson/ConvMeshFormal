#!/usr/bin/env python3
"""
scripts/check_paper_parity.py
=============================
Acyclic pure-stdlib paper-to-artifact parity verifier for `ConvMeshSpec` (`conv-mesh`).

Reads ONLY source artifacts (`lean4/`, `diagnostics/*.json`, `scripts/*.py`,
`blueprint/*`, `paper/main.tex`, `paper/references.bib`, `paper/figures/*.pdf`,
`README.md`, `PROOF_WALKTHROUGH.md`, `CITATION.cff`, `LICENSE`) with ZERO
dependency on compiled LaTeX `.aux` or `.pdf` files and ZERO disk writes
(safe on read-only mounts and under `python -O`).
"""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import re
import tomllib
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

CANONICAL_APACHE2_SHA256 = "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"

DOMAIN_MODULES = [
    "FencingAndOCC.lean",
    "HierarchicalSlotsAndHealth.lean",
    "MergeQueueAndDelegation.lean",
    "NatsRefinement.lean",
    "MailboxCacheAndTrust.lean",
    "CoupledProductAutomaton.lean",
    "TraceMonitor.lean",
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
    r"(?:c:/users/|c:\\users\\|/mnt/c/users/|/home/[a-z0-9_.-]+/|/users/[a-z0-9_.-]+/|\b(?:GATE-\d{2}|LB-TRAP-\d{2}|GAP-\d{2}|EXP-\d{3}[A-Z]?|P[12]-R\d+-Q\d{2}|Q\d{2})\b)",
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
    for tok in ("isUnsafe", "getImplementedBy?", "isExtern"):
        if tok not in clean:
            errors.append(f"AxiomCheck.lean missing fail-closed compiler-override check '{tok}'")
    m_decls = re.search(r"def\s+auditedDecls\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", clean, re.S)
    if not m_decls:
        errors.append("Missing auditedDecls list in AxiomCheck.lean")
        return [], errors
    decls = [d.split(".", 1)[1] for d in re.findall(r"`(ConvMeshSpec\.[A-Za-z0-9_]+)", m_decls.group(1))]
    if len(decls) != len(set(decls)):
        errors.append("Duplicate entry in auditedDecls")
    return decls, errors


def _check_balanced_delimiters(code_text: str) -> bool:
    stack: List[str] = []
    pairs = {"(": ")", "{": "}"}
    in_str = False
    i = 0
    while i < len(code_text):
        ch = code_text[i]
        if in_str:
            if ch == "\\" and i + 1 < len(code_text):
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
        elif ch in pairs:
            stack.append(pairs[ch])
        elif ch in (")", "}"):
            if not stack or stack[-1] != ch:
                return False
            stack.pop()
        i += 1
    return not stack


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


def check_parity(root: Path, *, conv_mesh_root: Optional[Path] = None) -> Dict[str, Any]:
    errors: List[str] = []
    lean_dir = root / "lean4" / "ConvMeshSpec"
    tex_path = root / "paper" / "main.tex"
    bib_path = root / "paper" / "references.bib"
    bench_path = root / "diagnostics" / "bench_report.json"
    linux_bench_path = root / "diagnostics" / "bench_report_linux.json"
    monitor_path = root / "diagnostics" / "trace_monitor_report.json"
    z3_path = root / "diagnostics" / "z3_crosscheck_report.json"
    fig_dir = root / "paper" / "figures"
    bp_dir = root / "blueprint"

    barrel_p = root / "lean4" / "ConvMeshSpec.lean"
    if not barrel_p.is_file():
        errors.append("Missing lean4/ConvMeshSpec.lean")
    else:
        barrel_txt = barrel_p.read_text(encoding="utf-8")
        if "v1.3.0" not in barrel_txt or "v1.2.0" in barrel_txt or "v1.1.1" in barrel_txt or "v1.1.0" in barrel_txt:
            errors.append("lean4/ConvMeshSpec.lean version banner must be v1.3.0")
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
    tm_main_path = root / "lean4" / "TraceMonitorMain.lean"
    tm_main_loc = 0
    if not tm_main_path.is_file():
        errors.append("Missing lean4/TraceMonitorMain.lean")
    else:
        tm_raw = tm_main_path.read_text(encoding="utf-8")
        tm_main_loc = len(tm_raw.splitlines())
        m_tm_forb = FORBIDDEN_LEAN_TOKEN_RE.search(strip_lean_comments(tm_raw))
        if m_tm_forb:
            errors.append(f"Forbidden Lean token '{m_tm_forb.group(1)}' in TraceMonitorMain.lean")
    if len(audited) != 40:
        errors.append(f"Expected 40 primary audited declarations in AxiomCheck.lean, found {len(audited)}")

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

    # 3. Row-by-row Table tab:rosetta LOC, inline AxiomCheck LOC & accurate abstract word count
    errors.extend(check_table_rosetta_rows(tex_clean, module_loc, domain_loc, combined_loc))
    for m_ax in re.finditer(r"\b(\d{2,4})(?:-|\s+)LOC\s+(?:in\s+)?\\(?:texttt|code)\{AxiomCheck\.lean\}", tex_clean):
        if int(m_ax.group(1)) != axiom_loc:
            errors.append(f"Stale inline AxiomCheck.lean LOC '{m_ax.group(0)}' in main.tex (expected {axiom_loc})")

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
        for req_field in ("howpublished", "eprint", "archiveprefix", "primaryclass", "url"):
            if not re.search(rf"\b{req_field}\s*=", ebody, re.I):
                errors.append(f"BibTeX @misc entry '{ekey}' missing {req_field} field")
        m_ap = re.search(r"\barchiveprefix\s*=\s*\{([^}]+)\}", ebody, re.I)
        if m_ap and m_ap.group(1).strip() != "arXiv":
            errors.append(f"BibTeX @misc entry '{ekey}' archiveprefix must be 'arXiv', got {m_ap.group(1)!r}")
    bbl_path = root / "paper" / "main.bbl"
    if bbl_path.is_file():
        bbl_raw = bbl_path.read_text(encoding="utf-8", errors="replace")
        if "???" in bbl_raw:
            errors.append("paper/main.bbl contains unresolved '???'")
        bbl_keys = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", bbl_raw))
        if bbl_keys != bib_keys:
            errors.append(
                f"Stale paper/main.bbl keys mismatch references.bib: "
                f"missing={sorted(bib_keys - bbl_keys)}, extra={sorted(bbl_keys - bib_keys)}"
            )

    # 5. Committed benchmark (Windows + Linux/NATS), live trace_monitor & full 29-audit Z3 report parity
    bench = json.loads(bench_path.read_text(encoding="utf-8"))
    z3_rep = json.loads(z3_path.read_text(encoding="utf-8"))
    if not bench.get("ok"):
        errors.append("bench_report.json ok != true")
    if not z3_rep.get("ok"):
        errors.append("z3_crosscheck_report.json ok != true")
    if not z3_rep.get("all_passed"):
        errors.append("z3_crosscheck_report.json all_passed != true")
    if not z3_rep.get("all_non_vacuous"):
        errors.append("z3_crosscheck_report.json all_non_vacuous != true")
    if int(z3_rep.get("k_step_bmc_depth", 0)) < 4:
        errors.append(
            f"Expected Z3 k_step_bmc_depth >= 4, found {z3_rep.get('k_step_bmc_depth')}"
        )
    z3_audits = z3_rep.get("audits", [])
    if int(z3_rep.get("audit_count", 0)) != 29 or len(z3_audits) != 29:
        errors.append(f"Expected 29 Z3 audits, found {len(z3_audits)}")
    if int(z3_rep.get("query_count", 0)) != 87:
        errors.append(f"Expected 87 Z3 queries, found {z3_rep.get('query_count')}")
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

    a1 = bench["axis1_hook_startup"]
    a2 = bench["axis2_concurrency_scaling"]
    a3 = bench["axis3_kv_cache_preservation"]
    a4 = bench["axis4_fault_containment"]
    ro = a1.get("profile_a_ro_ms", a1["profile_a_s_o_ms"])
    rw = a1.get("profile_a_rw_occ_ms")
    max_row = a2["scaling"][-1]
    mq = a2["worktree_merge_queue"]
    reap = a2["stale_pid_fencing_recovery"]
    if int(reap.get("reap_n", 0)) < 20:
        errors.append(f"bench_report.json expected reap_n >= 20, found {reap.get('reap_n')}")
    bench_needles = [
        f"n={a1['spawn_trials']}",
        f"{ro['p50']:.3f}",
        f"{ro['p95']:.3f}",
        f"{ro['p99']:.3f}",
        f"{a1['default_python_ms']['p50']:.3f}",
        f"{a1['inproc_pretool_ms']['p50']:.3f}",
        f"{a2['total_unguarded_lost_updates']}",
        f"{max_row['occ_wall_ms']:,.3f}",
        f"{reap['reap_ms']:.3f}",
        f"{mq['mean_merge_ms']:,.3f}",
        f"{a3['conv_mesh']['prefix_preserved_turns_pct']:.1f}",
        f"{a3['context_byte_reduction_pct']:.2f}",
        f"{a4['blocked_while_tainted']}/{a4['subsequent_workers_tested']}",
    ]
    if isinstance(rw, dict):
        bench_needles.append(f"{rw['p50']:.3f}")
    no_opt = a1.get("profile_a_ro_no_opt_ms")
    if isinstance(no_opt, dict):
        bench_needles.append(f"{no_opt['p50']:.3f}")
    if isinstance(max_row.get("cold_init_occ_wall_ms"), dict):
        bench_needles.append(f"{max_row['cold_init_occ_wall_ms']['median']:,.3f}")
    if isinstance(max_row.get("os_filelock_wall_ms"), dict):
        bench_needles.append(f"{max_row['os_filelock_wall_ms']['median']:,.3f}")
    if int(a2.get("total_os_filelock_lost_updates", -1)) != 0:
        errors.append("bench_report.json total_os_filelock_lost_updates != 0")
    if "total_expected_merges" in mq:
        bench_needles.append(f"{mq['merged_ok']}/{mq['total_expected_merges']}")
    if "control_blocked_while_tainted" in a4:
        bench_needles.append(f"{a4['control_blocked_while_tainted']}/{a4['subsequent_workers_tested']}")
    ng = a3.get("naive_hook_gossip")
    if not isinstance(ng, dict) or "injected_chars" not in ng:
        errors.append("bench_report.json missing axis3_kv_cache_preservation.naive_hook_gossip.injected_chars")
    else:
        bench_needles.append(f"{int(ng['injected_chars']):,}")
    for needle in bench_needles:
        if needle not in tex_clean:
            errors.append(f"Benchmark value '{needle}' missing from main.tex")

    linux_bench_ok = False
    if not linux_bench_path.is_file():
        errors.append("Missing diagnostics/bench_report_linux.json")
    else:
        lbench = json.loads(linux_bench_path.read_text(encoding="utf-8"))
        if not lbench.get("ok"):
            errors.append("bench_report_linux.json ok != true")
        la1 = lbench.get("axis1_hook_startup", {})
        la2 = lbench.get("axis2_concurrency_scaling", {})
        la2e = lbench.get("axis2e_nats_jetstream", {})
        if int(la2.get("total_split_brain_events", -1)) != 0:
            errors.append("bench_report_linux.json total_split_brain_events != 0")
        if not isinstance(la2e, dict) or not la2e:
            errors.append("bench_report_linux.json missing axis2e_nats_jetstream")
        else:
            if int(la2e.get("occ_split_brain_events", -1)) != 0:
                errors.append("bench_report_linux.json axis2e_nats_jetstream occ_split_brain_events != 0")
            if not la2e.get("parent_clear_rejected_all") or not la2e.get("writeahead_recovered_all"):
                errors.append("bench_report_linux.json axis2e_nats_jetstream write-ahead taint checks did not all pass")
            l_max = la2["scaling"][-1]
            lmq = la2["worktree_merge_queue"]
            linux_needles = [
                f"{la1['default_python_ms']['p50']:.3f}",
                f"{la1['inproc_pretool_ms']['p50']:.3f}",
                f"{la1['profile_a_ro_ms']['p50']:.3f}",
                f"{la1['profile_a_ro_no_opt_ms']['p50']:.3f}",
                f"{l_max['occ_wall_ms']:,.3f}",
                f"{l_max['cold_init_occ_wall_ms']['median']:,.3f}",
                f"{l_max['os_filelock_wall_ms']['median']:,.3f}",
                f"{la2['stale_pid_fencing_recovery']['reap_ms']:.3f}",
                f"{lmq['total_wall_ms']:,.3f}",
                f"{lmq['mean_merge_ms']:,.3f}",
                f"{la2e['slot_claim_release_median_ms']:.3f}",
                f"{la2e['writeahead_taint_reconcile_median_ms']:.3f}",
                f"{la2e['parent_clear_rejected_while_child_tainted']}/{la2e['writeahead_taint_reconcile_n']}",
                f"{la2e['occ_wave_median_ms']:.3f}",
            ]
            if int(la2.get("total_os_filelock_lost_updates", -1)) != 0:
                errors.append("bench_report_linux.json total_os_filelock_lost_updates != 0")
            for needle in linux_needles:
                if needle not in tex_clean:
                    errors.append(f"Linux/NATS benchmark value '{needle}' missing from main.tex")
            linux_bench_ok = bool(lbench.get("ok"))

    trace_monitor_ok = False
    if not monitor_path.is_file():
        errors.append("Missing diagnostics/trace_monitor_report.json")
    else:
        tm_rep = json.loads(monitor_path.read_text(encoding="utf-8"))
        if not tm_rep.get("ok") or not tm_rep.get("all_passed"):
            errors.append("trace_monitor_report.json ok/all_passed != true")
        w_tr = tm_rep.get("windows_live_trace", {})
        l_tr = tm_rep.get("linux_nats_live_trace", {})
        tampers = tm_rep.get("negative_tamper_checks", [])
        if not (w_tr.get("ok") and w_tr.get("all_states_safe") and w_tr.get("exit_code") == 0 and int(w_tr.get("checked_steps", 0)) > 0):
            errors.append("trace_monitor_report.json windows_live_trace failed")
        if not (l_tr.get("ok") and l_tr.get("all_states_safe") and l_tr.get("exit_code") == 0 and int(l_tr.get("checked_steps", 0)) > 0):
            errors.append("trace_monitor_report.json linux_nats_live_trace failed")
        if int(w_tr.get("expect_state_checkpoints", 0)) < 15 or int(l_tr.get("expect_state_checkpoints", 0)) < 15:
            errors.append("trace_monitor_report.json expected >= 15 live EXPECT_STATE checkpoints on both OS traces")
        if len(tampers) < 3:
            errors.append(f"trace_monitor_report.json expected >= 3 negative_tamper_checks, found {len(tampers)}")
        for tc in tampers:
            if tc.get("ok") is not False or tc.get("all_states_safe") is not False or int(tc.get("exit_code", 0)) == 0 or tc.get("reason") not in ("STEP_GUARD_VIOLATION", "STATE_MISMATCH"):
                errors.append(f"trace_monitor_report.json negative tamper check '{tc.get('name')}' did not reject cleanly")
        if not any(tc.get("reason") == "STATE_MISMATCH" for tc in tampers):
            errors.append("trace_monitor_report.json missing STATE_MISMATCH negative tamper check")
        tex_unesc = tex_clean.replace(r"\_", "_")
        tm_needles = [
            f"{w_tr.get('checked_steps')}/{w_tr.get('checked_steps')}",
            f"{float(w_tr.get('elapsed_ms', 0.0)):.3f}",
            f"{float(l_tr.get('elapsed_ms', 0.0)):.3f}",
            f"{len(tampers)}/{len(tampers)}",
            "STEP_GUARD_VIOLATION",
            "STATE_MISMATCH",
        ]
        for needle in tm_needles:
            if needle not in tex_unesc:
                errors.append(f"Trace monitor value '{needle}' missing from main.tex")
        trace_monitor_ok = bool(tm_rep.get("ok") and tm_rep.get("all_passed"))

    for stale_tok in (
        "sub-50",
        "16.9",
        "48.687",
        "54.643",
        "63.870",
        "69.993",
        "115.097",
        "15.898",
        "261.468",
        "464.568",
        "1,842.386",
        "4,833",
        "4,998",
    ):
        if stale_tok in tex_clean:
            errors.append(f"Stale pre-v1.3.0 metric token '{stale_tok}' found in main.tex")
    tex_first5 = "\n".join(tex_raw.splitlines()[:5])
    if r"\pdfoutput=1" not in tex_first5:
        errors.append("paper/main.tex missing \\pdfoutput=1 within first 5 lines for arXiv AutoTeX")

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

    # 7. Static HTML5 + SVG proof blueprint presence & 40-node coverage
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
        sig_blocks = re.findall(r'<pre class="sig"><code>(.*?)</code></pre>', html_txt, re.S)
        if len(sig_blocks) != len(audited):
            errors.append(f"Expected {len(audited)} blueprint signature blocks, found {len(sig_blocks)}")
        for idx, raw_sig in enumerate(sig_blocks, start=1):
            sig_plain = html.unescape(raw_sig)
            if not _check_balanced_delimiters(sig_plain):
                errors.append(f"Unbalanced ()/{{}} delimiters in blueprint/index.html signature #{idx}")
        pill_matches = re.findall(
            r'<rect class="pill"[^>]*\bwidth="([0-9.]+)"[^>]*/>\s*<text class="pill-text"[^>]*>(.*?)</text>',
            svg_txt,
            re.S,
        )
        if len(pill_matches) != len(audited):
            errors.append(f"Expected {len(audited)} SVG theorem pills, found {len(pill_matches)}")
        for w_str, raw_lbl in pill_matches:
            pill_w = float(w_str)
            lbl = html.unescape(raw_lbl).strip()
            est_w = len(lbl) * 6.5
            if est_w > pill_w - 12.0:
                errors.append(f"SVG pill text overflow ({est_w:.1f}px > {pill_w - 12.0:.1f}px): {lbl}")

    # 8. Cross-document metadata parity (README.md, PROOF_WALKTHROUGH.md, CITATION.cff, LICENSE, SECURITY.md, .zenodo.json)
    expected_ver = "1.3.0"
    doc_expect = {
        "README.md": [
            f"v{expected_ver}",
            f"{domain_loc:,}",
            f"{combined_loc:,}",
            f"{axiom_loc}",
            f"{source_thms}",
            "40",
            "29/29",
            "87",
            "12/12",
            "trace_monitor",
            "test_conv_mesh_formal_parity.py",
        ],
        "PROOF_WALKTHROUGH.md": [
            f"v{expected_ver}",
            f"{domain_loc:,}",
            f"{combined_loc:,}",
            f"{axiom_loc}",
            "40/40",
            "29/29",
            "12/12",
            "trace_monitor",
            *[f"{module_loc[m]}" for m in DOMAIN_MODULES],
        ],
        "CITATION.cff": [f'version: "{expected_ver}"', f"{domain_loc:,}", f"{combined_loc:,}", "29 tri-query Z3"],
        "SECURITY.md": ["12 automated", "tri-query"],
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
        if doc_name == "README.md" and "Camila.L.Johnson@proton.me" in txt:
            errors.append("README.md body must route via GitHub Issues/Discussions/PVR instead of personal email")

    m_avail = re.search(r"\\section\*\{Statements and Declarations\}.*", tex_clean, re.S)
    if m_avail and "Camila.L.Johnson@proton.me" in m_avail.group(0):
        errors.append("Statements and Declarations in main.tex must not contain personal email")

    lic_p = root / "LICENSE"
    if not lic_p.is_file():
        errors.append("Missing required root file: LICENSE")
    else:
        lic_sha = hashlib.sha256(lic_p.read_bytes()).hexdigest()
        if lic_sha != CANONICAL_APACHE2_SHA256:
            errors.append(f"LICENSE SHA-256 mismatch: expected {CANONICAL_APACHE2_SHA256}, got {lic_sha}")

    if not (root / "SECURITY.md").is_file():
        errors.append("Missing required root file: SECURITY.md")
    zen_p = root / ".zenodo.json"
    if not zen_p.is_file():
        errors.append("Missing required root file: .zenodo.json")
    else:
        zen = json.loads(zen_p.read_text(encoding="utf-8"))
        if zen.get("license") != "Apache-2.0" or zen.get("version") != expected_ver:
            errors.append(f".zenodo.json must specify license Apache-2.0 and version {expected_ver}")

    conv_mesh_checked = False
    if conv_mesh_root is not None:
        cm_root = Path(conv_mesh_root).expanduser().resolve()
        if not cm_root.is_dir():
            errors.append(f"--conv-mesh-root directory not found: {cm_root}")
        else:
            conv_mesh_checked = True
            pp_p = cm_root / "pyproject.toml"
            init_p = cm_root / "src" / "conv_mesh" / "__init__.py"
            pj_p = cm_root / "plugin_bundle" / "plugin.json"
            bench_py = cm_root / "benchmarks" / "run_benchmarks.py"
            min_cm_ver = (1, 2, 2)

            def _parse_semver(v: str) -> Optional[Tuple[int, int, int]]:
                m = re.match(r"^(\d+)\.(\d+)\.(\d+)$", v.strip())
                return (int(m.group(1)), int(m.group(2)), int(m.group(3))) if m else None

            pp_ver = ""
            if not pp_p.is_file():
                errors.append("Cross-repo miss: ConvMesh pyproject.toml not found")
            else:
                pp_ver = str((tomllib.loads(pp_p.read_text(encoding="utf-8")).get("project") or {}).get("version") or "")
                parsed_pp = _parse_semver(pp_ver)
                if parsed_pp is None or parsed_pp < min_cm_ver:
                    errors.append(
                        f"Cross-repo version mismatch in ConvMesh pyproject.toml: {pp_ver!r} < 1.2.2"
                    )
            init_ver = ""
            if init_p.is_file():
                m_init = re.search(r'^__version__\s*=\s*"([^"]+)"', init_p.read_text(encoding="utf-8"), re.M)
                init_ver = m_init.group(1) if m_init else ""
            parsed_init = _parse_semver(init_ver)
            if parsed_init is None or parsed_init < min_cm_ver:
                errors.append(
                    f"Cross-repo version mismatch in ConvMesh __init__.py: {init_ver!r} < 1.2.2"
                )
            pj_ver = ""
            if not pj_p.is_file():
                errors.append("Cross-repo miss: ConvMesh plugin_bundle/plugin.json not found")
            else:
                pj_ver = str(json.loads(pj_p.read_text(encoding="utf-8")).get("version") or "")
                parsed_pj = _parse_semver(pj_ver)
                if parsed_pj is None or parsed_pj < min_cm_ver:
                    errors.append(
                        f"Cross-repo version mismatch in ConvMesh plugin.json: {pj_ver!r} < 1.2.2"
                    )
            if pp_p.is_file() and pj_p.is_file() and init_ver and not (pp_ver == init_ver == pj_ver):
                errors.append(
                    f"Cross-repo internal ConvMesh version drift: pyproject={pp_ver!r}, __init__={init_ver!r}, plugin={pj_ver!r}"
                )
            if not bench_py.is_file():
                errors.append("Cross-repo miss: ConvMesh benchmarks/run_benchmarks.py not found")
            for doc_rel in ("docs/WORKSPACE_OPTIMIZATION_GUIDE.md", "docs/METRICS_REFERENCE.md"):
                doc_p = cm_root / doc_rel
                if doc_p.is_file():
                    doc_txt = doc_p.read_text(encoding="utf-8")
                    for stale_tok in ("48.687", "54.643"):
                        if stale_tok in doc_txt:
                            errors.append(f"Stale v1.1.1 metric '{stale_tok}' in ConvMesh {doc_rel}")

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
        "trace_monitor_main_loc": tm_main_loc,
        "module_loc": module_loc,
        "abstract_words": abs_words,
        "z3_audits": len(z3_audits),
        "bib_entries": len(bib_keys),
        "cited_entries": len(cited_keys),
        "figures_verified": figs_ok,
        "blueprint_verified": bp_html.is_file() and bp_svg.is_file(),
        "linux_bench_verified": linux_bench_ok,
        "trace_monitor_verified": trace_monitor_ok,
        "conv_mesh_cross_repo_verified": conv_mesh_checked,
        "errors": errors,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify ConvMeshSpec (conv-mesh) artifact parity.")
    parser.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    parser.add_argument(
        "--conv-mesh-root",
        default="",
        help="Optional path to companion ConvMesh package root for cross-repo version and harness parity.",
    )
    ns = parser.parse_args()
    cm_arg = Path(ns.conv_mesh_root).resolve() if ns.conv_mesh_root else None
    res = check_parity(Path(ns.root).resolve(), conv_mesh_root=cm_arg)
    print(json.dumps(res, indent=2, allow_nan=False))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
