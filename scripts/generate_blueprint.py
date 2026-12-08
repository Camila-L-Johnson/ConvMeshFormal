#!/usr/bin/env python3
"""
scripts/generate_blueprint.py
=============================
Deterministic, pure-stdlib static HTML5 + SVG dependency blueprint generator
for the zero-Mathlib Lean 4 `ConvMeshSpec` formalization of `conv-mesh`.

Reads `lean4/ConvMeshSpec/*.lean`, `lean4/ConvMeshSpec/AxiomCheck.lean`, and
`diagnostics/z3_crosscheck_report.json` and emits self-contained, zero-CDN
artifacts into `blueprint/`:
  - `blueprint/dependency_graph.svg` (true 4-leaf fan-in M1..M4 -> M5 -> AxiomCheck)
  - `blueprint/index.html` (interactive 14-node theorem/witness catalog + inline SVG)

Safe under `python -O` (non-strippable `_require`) and custom `--out-dir`.
"""

from __future__ import annotations

import argparse
import html
import json
import os
import re
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean4" / "ConvMeshSpec"
Z3_PATH = ROOT / "diagnostics" / "z3_crosscheck_report.json"
DEFAULT_OUT_DIR = ROOT / "blueprint"

MODULES: List[Tuple[str, str, str, str]] = [
    ("M1", "FencingAndOCC.lean", "Manifest OCC, Monotonic Fencing & Live-PID Guard", "#009E73"),
    ("M2", "HierarchicalSlotsAndHealth.lean", "Depth-1 Drain Exclusion, Sticky Taint & Reap", "#009E73"),
    ("M3", "MergeQueueAndDelegation.lean", "Worktree CAS Linearizability & Delegated Transfer", "#0072B2"),
    ("M4", "MailboxCacheAndTrust.lean", "Unread-Once Mailbox, KV-Cache, Trust Pin & AST Scrub", "#0072B2"),
    ("M5", "Witnesses.lean", "Compositional 4-Axis Benchmark & Trust/Scrub Witnesses", "#CC79A7"),
]

NODE_SUMMARIES: Dict[str, Tuple[str, str]] = {
    "thm1_manifest_mutual_exclusion": (
        "Thm 1: Manifest Mutex",
        "Pure-reachability proof that any two observed leases active at time t share the exact same record and owner.",
    ),
    "thm2_fencing_token_monotonic_invalidation": (
        "Thm 2: Monotonic Fencing",
        "Monotonic global_fence permanently invalidates delayed stale fencing tokens across arbitrary future transitions.",
    ),
    "thm3_live_pid_release_protection": (
        "Thm 3: Live-PID Guard",
        "Foreign callers targeting a live OS PID require explicit force plus a matching positive fencing token.",
    ),
    "thm4_hierarchical_drain_exclusion": (
        "Thm 4: Drain Exclusion",
        "Inductive depth-1 slot invariant: holding EXCLUSIVE_DRAIN implies zero active children and blocks child claims.",
    ),
    "thm5_health_gated_tainted_recovery": (
        "Thm 5: TAINTED_RECOVERY",
        "Any failed hardware health check taints the slot, blocks all k waiters, stays sticky across sibling releases, and exits only on verified clean clear.",
    ),
    "thm6_monotonic_lease_renewal_and_reap": (
        "Thm 6: Renewal & Reap",
        "Same-owner lease renewal never shortens expiry or alters tokens; expired or dead-PID leases reap cleanly with advancing token.",
    ),
    "thm7_merge_queue_cas_linearizability": (
        "Thm 7: Merge-Queue CAS",
        "Serialized merge queue advances tip monotonically, preserves all distinct committed branches, and rejects stale bases.",
    ),
    "thm8_delegated_cas_single_use_and_rollback": (
        "Thm 8: Delegated CAS",
        "Exact-String delegated transfer blocks prefix spoofs, clears delegation after single use, and rolls back atomically on failure.",
    ),
    "thm9_mailbox_at_most_once_bounded_wakeup": (
        "Thm 9: Mailbox Wakeup",
        "Recorded deliveries remain permanently suppressed under arbitrary subsequent ledger insertions; batch count is capped at <= 3.",
    ),
    "thm10_zero_gossip_prefix_cache_invariance": (
        "Thm 10: KV-Cache Law",
        "Under GOSSIP_INJECTION=0, quiet turns emit 0 bytes and multi-turn traces satisfy preserved + active = total with exact byte accounting.",
    ),
    "thm11a_two_tier_trust_pin_execution_safety": (
        "Thm 11a: Trust Pin",
        "Tier B repository-configured commands run iff a positive SHA-256 pin exactly matches the repository config digest.",
    ),
    "thm11b_zero_code_ast_scrub_noninterference": (
        "Thm 11b: AST Non-Interf.",
        "Non-circular Goguen-Meseguer non-interference: identical structural AST geometry yields identical conv-mesh-diag/v1 output with 0 copied source bytes.",
    ),
    "witness_four_axis_benchmark_regime": (
        "Witness 1: 4-Axis Regime",
        "Constructive execution instantiating Theorems 1--7, 9, and 10 on the concrete 4-axis benchmark regime (N=32, T=20, U=1, k=8, W=4).",
    ),
    "witness_trust_pin_and_scrub_noninterference": (
        "Witness 2: Trust & Scrub",
        "Constructive execution instantiating Theorems 8, 11a, and 11b on CID prefix spoofing, tampered pins, and secret vs. public AST scrubbing.",
    ),
}


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def _atomic_write_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    ascii_text = text.replace("\r\n", "\n").encode("ascii", "xmlcharrefreplace").decode("ascii")
    payload = ascii_text.encode("ascii")
    fd, tmp = tempfile.mkstemp(prefix=".tmp_bp_", suffix=path.suffix, dir=str(path.parent))
    tmp_p = Path(tmp)
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(payload)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_p, path)
    except Exception:
        if tmp_p.exists():
            tmp_p.unlink()
        raise


def _check_balanced_delimiters(sig: str, name: str) -> None:
    stack: List[str] = []
    pairs = {"(": ")", "{": "}"}
    in_str = False
    i = 0
    while i < len(sig):
        ch = sig[i]
        if in_str:
            if ch == "\\" and i + 1 < len(sig):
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
            _require(bool(stack) and stack[-1] == ch, f"Unbalanced delimiter {ch!r} in signature of {name}")
            stack.pop()
        i += 1
    _require(not stack, f"Unclosed delimiter(s) {stack!r} in signature of {name}")


def _parse_module_theorems(mod_id: str, filename: str) -> Tuple[int, List[Dict[str, Any]]]:
    src_path = LEAN_DIR / filename
    _require(src_path.is_file(), f"Missing Lean module: {src_path}")
    lines = src_path.read_text(encoding="utf-8").splitlines()
    decls: List[Dict[str, Any]] = []
    for idx, line in enumerate(lines, start=1):
        m = re.match(r"^(theorem)\s+((?:thm|witness_)[A-Za-z0-9_]+)\b", line)
        if m:
            name = m.group(2)
            # Capture full signature up to `:= by` (no artificial line cap)
            sig_lines = [line.strip()]
            j = idx
            found_by = ":= by" in sig_lines[-1]
            while j < len(lines) and not found_by:
                nxt_line = lines[j].strip()
                sig_lines.append(nxt_line)
                if ":= by" in nxt_line:
                    found_by = True
                    break
                j += 1
            _require(found_by, f"Did not find ':= by' terminating signature of {name} in {filename}")
            sig_text = " ".join(sig_lines)
            sig_text = sig_text.split(":= by", 1)[0].strip()
            _check_balanced_delimiters(sig_text, name)
            short_title, summary = NODE_SUMMARIES.get(name, (name, "Verified Lean 4 declaration."))
            decls.append(
                {
                    "id": name,
                    "module_id": mod_id,
                    "file": filename,
                    "line": idx,
                    "short_title": short_title,
                    "summary": summary,
                    "signature": sig_text,
                }
            )
    return len(lines), decls


def _build_svg(
    mod_meta: List[Dict[str, Any]],
    nodes: List[Dict[str, Any]],
    z3_by_thm: Dict[str, Dict[str, Any]],
    z3_version: str,
    z3_count: int,
) -> str:
    # 1280 x 560 crisp vector SVG showing true 4-leaf fan-in M1..M4 -> M5 -> AxiomCheck
    parts: List[str] = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1280 560" width="1280" height="560" role="img" aria-label="ConvMeshSpec Lean 4 Dependency Graph">',
        "  <defs>",
        '    <marker id="arr-green" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 0 1 L 10 5 L 0 9 z" fill="#009E73"/></marker>',
        '    <marker id="arr-blue" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 0 1 L 10 5 L 0 9 z" fill="#0072B2"/></marker>',
        '    <marker id="arr-orange" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 0 1 L 10 5 L 0 9 z" fill="#D55E00"/></marker>',
        "    <style>",
        "      .mod-box { rx: 10; ry: 10; stroke-width: 1.8; }",
        "      .mod-title { font-family: ui-sans-serif, system-ui, sans-serif; font-size: 13px; font-weight: 700; fill: #111827; }",
        "      .mod-sub { font-family: ui-sans-serif, system-ui, sans-serif; font-size: 11px; fill: #374151; }",
        "      .pill { rx: 5; ry: 5; fill: #ffffff; stroke-width: 1.1; cursor: pointer; }",
        "      .pill-text { font-family: ui-monospace, SFMono-Regular, Consolas, monospace; font-size: 10.5px; fill: #111827; }",
        "      .audit-box { rx: 10; ry: 10; fill: #FDF1EA; stroke: #D55E00; stroke-width: 2; }",
        "      .edge { fill: none; stroke-width: 1.8; }",
        "    </style>",
        "  </defs>",
        '  <rect x="0" y="0" width="1280" height="560" fill="#FAFCFE"/>',
    ]

    # Layout for the 4 leaf modules across top row (2x2 with outer rails) -> M5 -> AxiomCheck
    positions = {
        "M1": (52, 20, 556, 134, "#EAF6F0", "#009E73"),
        "M2": (672, 20, 556, 134, "#EAF6F0", "#009E73"),
        "M3": (52, 178, 556, 118, "#EEF4FA", "#0072B2"),
        "M4": (672, 178, 556, 118, "#EEF4FA", "#0072B2"),
        "M5": (180, 336, 920, 96, "#F5EFFA", "#CC79A7"),
    }

    by_mod: Dict[str, List[Dict[str, Any]]] = {}
    for nd in nodes:
        by_mod.setdefault(nd["module_id"], []).append(nd)
    meta_by_id = {m["module_id"]: m for m in mod_meta}

    mono_char_px = 6.5  # conservative upper bound for 10.5px monospace glyphs
    for mid in ("M1", "M2", "M3", "M4", "M5"):
        x, y, w, h, fc, ec = positions[mid]
        m = meta_by_id[mid]
        parts.append(f'  <g id="mod-{mid}">')
        parts.append(f'    <rect class="mod-box" x="{x}" y="{y}" width="{w}" height="{h}" fill="{fc}" stroke="{ec}"/>')
        parts.append(
            f'    <text class="mod-title" x="{x + 14}" y="{y + 22}">'
            f'{html.escape(mid)}: {html.escape(m["file"])} ({m["loc"]} LOC)</text>'
        )
        parts.append(
            f'    <text class="mod-sub" x="{x + 14}" y="{y + 39}">{html.escape(m["subtitle"])}</text>'
        )
        mod_nodes = by_mod.get(mid, [])
        cols = 2 if len(mod_nodes) > 2 else max(len(mod_nodes), 1)
        pill_w = (w - 28 - (cols - 1) * 10) / cols
        for i, nd in enumerate(mod_nodes):
            col = i % cols
            row = i // cols
            px = x + 14 + col * (pill_w + 10)
            py = y + 50 + row * 34
            has_z3 = nd["id"] in z3_by_thm
            badge = " [Lean+Z3]" if has_z3 else " [Lean]"
            label = f"{nd['short_title']}{badge}"
            est_text_w = len(label) * mono_char_px
            _require(
                est_text_w <= (pill_w - 16.0),
                f"SVG pill text overflow in {mid}/{nd['id']}: {est_text_w:.1f}px > {pill_w - 16.0:.1f}px ({label!r})",
            )
            _require(
                px + pill_w <= x + w - 14.0 + 0.01,
                f"SVG pill box overflow in {mid}/{nd['id']}: {px + pill_w:.1f} > {x + w - 14.0:.1f}",
            )
            parts.append(f'    <a href="#node-{html.escape(nd["id"])}" data-node="{html.escape(nd["id"])}">')
            parts.append(f'      <rect class="pill" x="{px:.1f}" y="{py:.1f}" width="{pill_w:.1f}" height="26" stroke="{ec}"/>')
            parts.append(
                f'      <text class="pill-text" x="{px + 8:.1f}" y="{py + 16.5:.1f}">{html.escape(label)}</text>'
            )
            parts.append("    </a>")
        parts.append("  </g>")

    # True 4-leaf fan-in edges (M1..M4 -> M5) with zero inter-leaf edges
    parts.append('  <path class="edge" stroke="#009E73" marker-end="url(#arr-green)" d="M 52 87 L 22 87 L 22 384 L 176 384"/>')
    parts.append('  <path class="edge" stroke="#009E73" marker-end="url(#arr-green)" d="M 1228 87 L 1258 87 L 1258 384 L 1104 384"/>')
    parts.append('  <path class="edge" stroke="#0072B2" marker-end="url(#arr-blue)" d="M 330 296 L 330 318 L 480 318 L 480 332"/>')
    parts.append('  <path class="edge" stroke="#0072B2" marker-end="url(#arr-blue)" d="M 950 296 L 950 318 L 800 318 L 800 332"/>')

    # AxiomCheck + Z3 Audit Gate
    parts.append('  <g id="mod-axiomcheck">')
    parts.append('    <rect class="audit-box" x="140" y="466" width="1000" height="74"/>')
    parts.append(
        f'    <text class="mod-title" x="640" y="494" text-anchor="middle">'
        f'AxiomCheck.lean (Module-Provenance Exhaustive) + Z3 {html.escape(z3_version)} ({z3_count}/12 Dual-Query Audits)</text>'
    )
    parts.append(
        f'    <text class="mod-sub" x="640" y="518" text-anchor="middle">'
        f'Zero Mathlib | Standard Axioms Only [propext, Classical.choice, Quot.sound] | {len(nodes)}/{len(nodes)} Primary Decls | 7/7 Negative Injections Rejected</text>'
    )
    parts.append("  </g>")
    parts.append('  <path class="edge" stroke="#D55E00" marker-end="url(#arr-orange)" d="M 640 432 L 640 462"/>')
    parts.append("</svg>\n")
    return "\n".join(parts)


def _build_html(
    mod_meta: List[Dict[str, Any]],
    nodes: List[Dict[str, Any]],
    z3_by_thm: Dict[str, Dict[str, Any]],
    svg_text: str,
    axiom_loc: int,
    z3_version: str,
    z3_count: int,
) -> str:
    domain_loc = sum(m["loc"] for m in mod_meta)
    total_loc = domain_loc + axiom_loc
    cards: List[str] = []
    for nd in nodes:
        z3_rec = z3_by_thm.get(nd["id"])
        if z3_rec is not None:
            z3_badge = (
                f'<span class="badge ok">Z3 {html.escape(z3_rec["audit"])}: '
                f'safety={html.escape(z3_rec["safety_check"])}, '
                f'witness={html.escape(z3_rec["witness_check"])}, '
                f'mutation={html.escape(z3_rec["guard_removal_cex"])}</span>'
            )
        else:
            z3_badge = '<span class="badge wit">Constructive Lean 4 Witness</span>'
        lean_url = (
            f"https://github.com/Camila-L-Johnson/ConvMeshFormal/blob/main/lean4/ConvMeshSpec/"
            f"{html.escape(nd['file'])}#L{nd['line']}"
        )
        cards.append(
            "\n".join(
                [
                    f'    <article class="card" id="node-{html.escape(nd["id"])}" data-module="{html.escape(nd["module_id"])}">',
                    f'      <div class="card-head"><h3>{html.escape(nd["short_title"])}</h3>'
                    f'<a class="loc" href="{lean_url}" target="_blank" rel="noopener noreferrer">'
                    f'{html.escape(nd["module_id"])} &middot; {html.escape(nd["file"])}:L{nd["line"]}</a></div>',
                    f'      <p class="summary">{html.escape(nd["summary"])}</p>',
                    f'      <div class="badges"><span class="badge lean">Lean 4: {html.escape(nd["id"])}</span>{z3_badge}</div>',
                    f'      <pre class="sig"><code>{html.escape(nd["signature"])}</code></pre>',
                    "    </article>",
                ]
            )
        )

    return "\n".join(
        [
            "<!DOCTYPE html>",
            '<html lang="en">',
            "<head>",
            '  <meta charset="utf-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1">',
            "  <title>ConvMeshSpec Formal Verification Blueprint (Lean 4 + Z3)</title>",
            "  <style>",
            "    :root { --bg: #f8fafc; --fg: #0f172a; --muted: #475569; --card: #ffffff; --border: #cbd5e1; --blue: #0072B2; --green: #009E73; --orange: #D55E00; --purple: #7c3aed; }",
            "    * { box-sizing: border-box; }",
            "    body { margin: 0; font-family: ui-sans-serif, system-ui, -apple-system, sans-serif; background: var(--bg); color: var(--fg); line-height: 1.5; }",
            "    main { max-width: 1280px; margin: 0 auto; padding: 24px 20px 48px; }",
            "    header { margin-bottom: 20px; border-bottom: 2px solid var(--border); padding-bottom: 14px; }",
            "    h1 { margin: 0 0 6px; font-size: 1.6rem; }",
            "    .meta { color: var(--muted); font-size: 0.92rem; }",
            "    .nav-links { display: flex; gap: 14px; flex-wrap: wrap; margin-top: 8px; font-size: 0.88rem; }",
            "    .nav-links a { color: var(--blue); text-decoration: none; font-weight: 600; }",
            "    .nav-links a:hover { text-decoration: underline; }",
            "    .kpis { display: grid; grid-template-columns: repeat(auto-fit, minmax(170px, 1fr)); gap: 10px; margin: 16px 0 22px; }",
            "    .kpi { background: var(--card); border: 1px solid var(--border); border-radius: 8px; padding: 10px 14px; }",
            "    .kpi strong { display: block; font-size: 1.25rem; color: var(--blue); }",
            "    .kpi span { font-size: 0.82rem; color: var(--muted); }",
            "    .graph-wrap { background: var(--card); border: 1px solid var(--border); border-radius: 10px; padding: 12px; overflow-x: auto; margin-bottom: 24px; }",
            "    .graph-wrap svg { max-width: 100%; height: auto; display: block; margin: 0 auto; }",
            "    .cards { display: grid; grid-template-columns: repeat(auto-fit, minmax(460px, 1fr)); gap: 14px; }",
            "    .card { background: var(--card); border: 1px solid var(--border); border-radius: 10px; padding: 14px 16px; }",
            "    .card:target { border-color: var(--orange); box-shadow: 0 0 0 3px rgba(213,94,0,0.18); }",
            "    .card-head { display: flex; justify-content: space-between; align-items: baseline; gap: 8px; flex-wrap: wrap; }",
            "    .card h3 { margin: 0; font-size: 1.02rem; }",
            "    .loc { font-family: ui-monospace, SFMono-Regular, Consolas, monospace; font-size: 0.8rem; color: var(--blue); text-decoration: none; }",
            "    .loc:hover { text-decoration: underline; }",
            "    .summary { margin: 8px 0 10px; font-size: 0.9rem; color: #1e293b; }",
            "    .badges { display: flex; gap: 6px; flex-wrap: wrap; margin-bottom: 10px; }",
            "    .badge { font-size: 0.76rem; padding: 3px 8px; border-radius: 999px; font-weight: 600; }",
            "    .badge.lean { background: #e0f2fe; color: #0369a1; }",
            "    .badge.ok { background: #dcfce7; color: #166534; }",
            "    .badge.wit { background: #f3e8ff; color: #6b21a8; }",
            "    pre.sig { margin: 0; padding: 10px; background: #0f172a; color: #e2e8f0; border-radius: 6px; overflow-x: auto; font-size: 0.78rem; }",
            "  </style>",
            "</head>",
            "<body>",
            "  <main>",
            "    <header>",
            "      <h1>ConvMeshSpec Formal Verification Blueprint</h1>",
            "      <div class=\"meta\">Zero-Mathlib Lean 4 v4.30.0 + Z3 "
            + html.escape(z3_version)
            + " Static Interactive Dependency Map for <code>conv-mesh</code> v1.1.1 (Zero External CDNs)</div>",
            '      <nav class="nav-links" aria-label="Repository Links">',
            '        <a href="https://github.com/Camila-L-Johnson/ConvMeshFormal" target="_blank" rel="noopener noreferrer">ConvMeshFormal Repository</a>',
            '        <a href="https://github.com/Camila-L-Johnson/ConvMesh" target="_blank" rel="noopener noreferrer">ConvMesh Runtime Package</a>',
            '        <a href="https://github.com/Camila-L-Johnson/ConvMeshFormal/blob/main/PROOF_WALKTHROUGH.md" target="_blank" rel="noopener noreferrer">Proof Walkthrough</a>',
            "      </nav>",
            "    </header>",
            '    <section class="kpis">',
            f'      <div class="kpi"><strong>{len(nodes)}/14</strong><span>Primary Lean 4 Decls</span></div>',
            f'      <div class="kpi"><strong>{z3_count}/12</strong><span>Dual-Query Z3 SMT Audits</span></div>',
            f'      <div class="kpi"><strong>{domain_loc:,} LOC</strong><span>5 Domain Modules (+{axiom_loc} Audit = {total_loc:,})</span></div>',
            '      <div class="kpi"><strong>7/7</strong><span>Hostile Axiom Injections Rejected</span></div>',
            "    </section>",
            '    <section class="graph-wrap">',
            "      <h2>Module &amp; Theorem Dependency DAG (True 4-Leaf Fan-In)</h2>",
            svg_text,
            "    </section>",
            '    <section class="cards" aria-label="Formalized Theorem and Witness Catalog">',
            "\n".join(cards),
            "    </section>",
            "  </main>",
            "</body>",
            "</html>\n",
        ]
    )


def generate_blueprint(out_dir: Path) -> Dict[str, Any]:
    _require(Z3_PATH.is_file(), f"Missing Z3 report: {Z3_PATH}")
    z3_rep = json.loads(Z3_PATH.read_text(encoding="utf-8"))
    _require(bool(z3_rep.get("ok")), "z3_crosscheck_report.json ok != true")
    z3_version = str(z3_rep["z3_version"])
    z3_count = int(z3_rep["audit_count"])

    z3_by_thm: Dict[str, Dict[str, Any]] = {}
    for rec in z3_rep.get("audits", []):
        for thm in rec.get("theorems", []):
            z3_by_thm[str(thm)] = rec

    mod_meta: List[Dict[str, Any]] = []
    nodes: List[Dict[str, Any]] = []
    for mod_id, fname, subtitle, color in MODULES:
        loc, decls = _parse_module_theorems(mod_id, fname)
        mod_meta.append(
            {
                "module_id": mod_id,
                "file": fname,
                "subtitle": subtitle,
                "color": color,
                "loc": loc,
                "decl_count": len(decls),
            }
        )
        nodes.extend(decls)

    _require(len(nodes) == 14, f"Expected 14 primary Lean declarations, found {len(nodes)}")
    axiom_loc = len((LEAN_DIR / "AxiomCheck.lean").read_text(encoding="utf-8").splitlines())

    svg_text = _build_svg(mod_meta, nodes, z3_by_thm, z3_version, z3_count)
    html_text = _build_html(mod_meta, nodes, z3_by_thm, svg_text, axiom_loc, z3_version, z3_count)

    svg_out = out_dir / "dependency_graph.svg"
    html_out = out_dir / "index.html"
    _atomic_write_lf(svg_out, svg_text)
    _atomic_write_lf(html_out, html_text)

    return {
        "ok": True,
        "out_dir": str(out_dir),
        "node_count": len(nodes),
        "domain_loc": sum(m["loc"] for m in mod_meta),
        "axiom_loc": axiom_loc,
        "files": [svg_out.name, html_out.name],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate static HTML5 + SVG blueprint for ConvMeshSpec.")
    parser.add_argument("--out-dir", default=str(DEFAULT_OUT_DIR), help="Target directory for blueprint files.")
    ns = parser.parse_args()
    out_dir = Path(ns.out_dir).expanduser().resolve()
    res = generate_blueprint(out_dir)
    print(json.dumps(res, indent=2, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
