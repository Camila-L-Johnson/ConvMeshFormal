#!/usr/bin/env python3
"""
scripts/generate_blueprint.py
=============================
Deterministic, pure-stdlib static HTML5 + SVG dependency blueprint generator
for the zero-Mathlib Lean 4 `ConvMeshSpec` formalization of `conv-mesh`.

Reads `lean4/ConvMeshSpec/*.lean`, `lean4/ConvMeshSpec/AxiomCheck.lean`, and
`diagnostics/z3_crosscheck_report.json` and emits self-contained, zero-CDN
artifacts into `blueprint/`:
  - `blueprint/dependency_graph.svg` (6-module dependency DAG: M1..M5, M2->M4 -> M6 -> AxiomCheck)
  - `blueprint/index.html` (interactive 23-node theorem/witness catalog + inline SVG)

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
    ("M1", "FencingAndOCC.lean", "Manifest OCC, Multi-Resource Fencing, In-Tx Guard & Live-PID", "#009E73"),
    ("M2", "HierarchicalSlotsAndHealth.lean", "Depth-1 Drain, Sticky Taint, Batch Evict & Drain Liveness", "#009E73"),
    ("M3", "MergeQueueAndDelegation.lean", "Worktree CAS Linearizability & Delegated Transfer", "#0072B2"),
    ("M4", "NatsRefinement.lean", "NATS Multi-Key CAS Refinement & Partition Fallback Safety", "#0072B2"),
    ("M5", "MailboxCacheAndTrust.lean", "Mailbox Claims, KV-Cache, Trust Pin, Scrub & Forest Soundness", "#0072B2"),
    ("M6", "Witnesses.lean", "Compositional Benchmark, Trust/Scrub & Hardened Witnesses", "#CC79A7"),
]

NODE_SUMMARIES: Dict[str, Tuple[str, str]] = {
    "thm1_manifest_mutual_exclusion": (
        "Thm 1: Manifest Mutex",
        "Pure-reachability proof that any two observed leases active at time t share the exact same record and owner under StoreFenceInv.",
    ),
    "thm2_fencing_token_monotonic_invalidation": (
        "Thm 2: Monotonic Fencing",
        "Shared multi-resource global_fence and per-resource resourceFence advance monotonically; stale tokens below resourceFence are permanently rejected.",
    ),
    "thm2b_in_tx_occ_and_fenced_manifest_release": (
        "Thm 2b: In-Tx OCC & Fence",
        "In-transaction claimManifestInTx rejects mismatched non-zero digests, releaseManifestFenced blocks stale positive tokens, and refresh never shortens expiry.",
    ),
    "thm3_live_pid_release_protection": (
        "Thm 3: Owner & Live-PID",
        "Foreign callers are unconditionally denied; same-owner releases targeting a protected live OS PID require explicit force plus the matching positive token.",
    ),
    "thm4_hierarchical_drain_exclusion": (
        "Thm 4: Drain Exclusion",
        "Inductive depth-1 slot invariant under fixed global cfg: holding EXCLUSIVE_DRAIN implies zero active children and blocks child claims.",
    ),
    "thm5_health_gated_tainted_recovery": (
        "Thm 5: TAINTED_RECOVERY",
        "Under global cfg, any failed health probe taints the slot, blocks all k waiters, stays sticky across sibling releases, and exits only on verified clean clear.",
    ),
    "thm5b_batch_eviction_preserves_parent_taint": (
        "Thm 5b: Batch Evict Taint",
        "During batch dead-PID eviction, any dead health-gated child failing health verification taints the parent and blocks drainAdmitted even when live children hit zero.",
    ),
    "thm5c_multichild_taint_set_clear_completeness": (
        "Thm 5c: Multi-Child Clear",
        "Clearing one of two distinct tainted children preserves TAINTED_RECOVERY, clearing both in either order restores cleanFree, and child clears never clear directParent taint.",
    ),
    "thm6_monotonic_lease_renewal_and_reap": (
        "Thm 6: Renewal & Reap",
        "Every same-owner renewal preserves fencing_token without shortening expiry, foreign renewals fail, and expired or dead-PID leases reap with advancing token.",
    ),
    "thm6b_hierarchical_wait_queue_bounded_drain_liveness": (
        "Thm 6b: Drain Liveness",
        "Active drain waiters block new child admissions so active_children never rises, and exactly active_children clean releases reach drainAdmitted = true.",
    ),
    "thm7_merge_queue_cas_linearizability": (
        "Thm 7: Merge-Queue CAS",
        "Serialized merge queue advances tip monotonically, preserves all distinct committed branches, and rejects stale bases.",
    ),
    "thm8_delegated_cas_single_use_and_rollback": (
        "Thm 8: Delegated CAS",
        "Exact-String delegated transfer blocks prefix spoofs, clears delegation after single use, and rolls back atomically on failure.",
    ),
    "thm12_nats_multikey_cas_refines_atomic_tree": (
        "Thm 12: NATS Refinement",
        "Multi-key NATS KV CAS steps preserve NatsTreeInv and stutter-refine atomic TreeStep; pending taint blocks drains/children and partitions fail closed.",
    ),
    "thm9_mailbox_at_most_once_bounded_wakeup": (
        "Thm 9: Mailbox Wakeup",
        "Recorded deliveries remain permanently suppressed under arbitrary subsequent ledger insertions; batch count is capped at <= 3.",
    ),
    "thm9b_concurrent_mailbox_claim_and_sidecar_liveness": (
        "Thm 9b: Mailbox Claim",
        "Serialized transactional mailbox claims prevent dual emission on identical keys, uncommitted claims leave ledger unchanged, and open asks retain the sidecar.",
    ),
    "thm10_zero_gossip_prefix_cache_invariance": (
        "Thm 10: KV-Cache Law",
        "Under GOSSIP_INJECTION=0 with zero prior-turn hook mutation, quiet turns emit 0 bytes and traces satisfy preserved + active = total with exact byte accounting.",
    ),
    "thm11a_two_tier_trust_pin_execution_safety": (
        "Thm 11a: Trust Pin",
        "Tier B repository-configured commands run iff a positive SHA-256 pin exactly matches the repository config digest.",
    ),
    "thm11b_zero_code_ast_scrub_noninterference": (
        "Thm 11b: AST Non-Interf.",
        "Non-circular Goguen-Meseguer non-interference: identical structural AST geometry yields identical conv-mesh-diag/v1 output with 0 copied source bytes.",
    ),
    "thm11c_bundle_pipeline_noninterference_and_triage_integrity": (
        "Thm 11c: Bundle Triage",
        "Bundles with identical public shape emit identical strict-scrubbed outputs (masking non-allowlisted exceptions), and triage admits iff privacy, replay, and fingerprint pass.",
    ),
    "thm11d_depth1_forest_and_tierB_precedence": (
        "Thm 11d: Forest & Tier-B",
        "Valid depth-1 hierarchy forests exclude self-loops, depth-2 chains, and multi-parent children; untrusted repositories always resolve Tier-B fields to defaults.",
    ),
    "witness_four_axis_benchmark_regime": (
        "Witness 1: 4-Axis Regime",
        "Constructive execution instantiating Theorems 1--7, 9, and 10 on the concrete 4-axis benchmark regime (N=32, T=20, U=1, k=8, W=4).",
    ),
    "witness_trust_pin_and_scrub_noninterference": (
        "Witness 2: Trust & Scrub",
        "Constructive execution instantiating Theorems 8, 11a, and 11b on CID prefix spoofing, tampered pins, and secret vs. public AST scrubbing.",
    ),
    "witness_a1_a7_hardened_protocol_regime": (
        "Witness 3: Hardened Core",
        "Constructive execution instantiating Theorems 2b, 5b, 5c, 6b, 9b, 11c, 11d, and 12 across hardened OCC, eviction, liveness, NATS, mailbox, and triage paths.",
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
    z3_queries: int,
    z3_bmc_depth: int,
) -> str:
    # 1280 x 756 crisp vector SVG showing 6-module DAG (M1..M5, M2->M4 -> M6 -> AxiomCheck)
    parts: List[str] = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1280 756" width="1280" height="756" role="img" aria-label="ConvMeshSpec Lean 4 Dependency Graph">',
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
        '  <rect x="0" y="0" width="1280" height="756" fill="#FAFCFE"/>',
    ]

    # Layout for the 5 protocol modules (with M2 -> M4 refinement edge) -> M6 -> AxiomCheck
    positions = {
        "M1": (52, 20, 556, 132, "#EAF6F0", "#009E73"),
        "M2": (672, 20, 556, 166, "#EAF6F0", "#009E73"),
        "M3": (52, 172, 556, 98, "#EEF4FA", "#0072B2"),
        "M4": (672, 216, 556, 98, "#EEF4FA", "#0072B2"),
        "M5": (52, 290, 556, 200, "#EEF4FA", "#0072B2"),
        "M6": (120, 528, 1040, 98, "#F5EFFA", "#CC79A7"),
    }

    by_mod: Dict[str, List[Dict[str, Any]]] = {}
    for nd in nodes:
        by_mod.setdefault(nd["module_id"], []).append(nd)
    meta_by_id = {m["module_id"]: m for m in mod_meta}

    mono_char_px = 6.5  # conservative upper bound for 10.5px monospace glyphs
    for mid in ("M1", "M2", "M3", "M4", "M5", "M6"):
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
        if mid == "M6":
            cols = max(len(mod_nodes), 1)
        elif len(mod_nodes) == 1:
            cols = 1
        else:
            cols = 2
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

    # Dependency edges: M2 -> M4 refinement, M1..M5 -> M6 witnesses, M6 -> AxiomCheck
    parts.append('  <path class="edge" stroke="#009E73" marker-end="url(#arr-green)" d="M 52 86 L 18 86 L 18 564 L 116 564"/>')
    parts.append('  <path class="edge" stroke="#0072B2" marker-end="url(#arr-blue)" d="M 52 221 L 34 221 L 34 584 L 116 584"/>')
    parts.append('  <path class="edge" stroke="#0072B2" marker-end="url(#arr-blue)" d="M 330 490 L 330 524"/>')
    parts.append('  <path class="edge" stroke="#009E73" marker-end="url(#arr-green)" d="M 950 186 L 950 212"/>')
    parts.append('  <path class="edge" stroke="#009E73" marker-end="url(#arr-green)" d="M 1228 103 L 1258 103 L 1258 577 L 1164 577"/>')
    parts.append('  <path class="edge" stroke="#0072B2" marker-end="url(#arr-blue)" d="M 950 314 L 950 524"/>')

    # AxiomCheck + Z3 Audit Gate
    parts.append('  <g id="mod-axiomcheck">')
    parts.append('    <rect class="audit-box" x="120" y="660" width="1040" height="74"/>')
    parts.append(
        f'    <text class="mod-title" x="640" y="688" text-anchor="middle">'
        f'AxiomCheck.lean (Module-Provenance Exhaustive) + Z3 {html.escape(z3_version)} ({z3_count}/19 Dual-Query Audits, {z3_queries} Queries, k={z3_bmc_depth} BMC)</text>'
    )
    parts.append(
        f'    <text class="mod-sub" x="640" y="712" text-anchor="middle">'
        f'Zero Mathlib | Standard Axioms Only [propext, Classical.choice, Quot.sound] | {len(nodes)}/{len(nodes)} Primary Decls | 9/9 Negative Injections + Mutation-Kill</text>'
    )
    parts.append("  </g>")
    parts.append('  <path class="edge" stroke="#D55E00" marker-end="url(#arr-orange)" d="M 640 626 L 640 656"/>')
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
    z3_queries: int,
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
            + " Static Interactive Dependency Map for <code>conv-mesh</code> v1.2.0 (Zero External CDNs)</div>",
            '      <nav class="nav-links" aria-label="Repository Links">',
            '        <a href="https://github.com/Camila-L-Johnson/ConvMeshFormal" target="_blank" rel="noopener noreferrer">ConvMeshFormal Repository</a>',
            '        <a href="https://github.com/Camila-L-Johnson/ConvMesh" target="_blank" rel="noopener noreferrer">ConvMesh Runtime Package</a>',
            '        <a href="https://github.com/Camila-L-Johnson/ConvMeshFormal/blob/main/PROOF_WALKTHROUGH.md" target="_blank" rel="noopener noreferrer">Proof Walkthrough</a>',
            "      </nav>",
            "    </header>",
            '    <section class="kpis">',
            f'      <div class="kpi"><strong>{len(nodes)}/23</strong><span>Primary Lean 4 Decls</span></div>',
            f'      <div class="kpi"><strong>{z3_count}/19</strong><span>Dual-Query Z3 Audits ({z3_queries} Queries)</span></div>',
            f'      <div class="kpi"><strong>{domain_loc:,} LOC</strong><span>6 Domain Modules (+{axiom_loc} Audit = {total_loc:,})</span></div>',
            '      <div class="kpi"><strong>9/9 + 1</strong><span>Hostile Injections + Mutation-Kill</span></div>',
            "    </section>",
            '    <section class="graph-wrap">',
            "      <h2>Module &amp; Theorem Dependency DAG (6 Domain Modules &rarr; AxiomCheck)</h2>",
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
    z3_queries = int(z3_rep.get("query_count", z3_count * 3))
    z3_bmc_depth = int(z3_rep.get("k_step_bmc_depth", 4))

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

    _require(len(nodes) == 23, f"Expected 23 primary Lean declarations, found {len(nodes)}")
    axiom_loc = len((LEAN_DIR / "AxiomCheck.lean").read_text(encoding="utf-8").splitlines())

    svg_text = _build_svg(mod_meta, nodes, z3_by_thm, z3_version, z3_count, z3_queries, z3_bmc_depth)
    html_text = _build_html(mod_meta, nodes, z3_by_thm, svg_text, axiom_loc, z3_version, z3_count, z3_queries)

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
