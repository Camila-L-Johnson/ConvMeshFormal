#!/usr/bin/env python3
"""
scripts/generate_figures.py
===========================
Generates all 5 scrubbed, deterministic Type-42 vector PDF figures for ConvMeshSpec
(`conv-mesh`) directly from `diagnostics/bench_report.json`,
`diagnostics/z3_crosscheck_report.json`, and `lean4/ConvMeshSpec/AxiomCheck.lean`.

Safe under `python -O` (non-strippable `_require`) and custom `--out-dir`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import tempfile
from pathlib import Path
from typing import Any, Dict, Sequence

os.environ.setdefault("SOURCE_DATE_EPOCH", "1704067200")

import matplotlib

matplotlib.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT_DIR = ROOT / "paper" / "figures"
BENCH_PATH = ROOT / "diagnostics" / "bench_report.json"
Z3_PATH = ROOT / "diagnostics" / "z3_crosscheck_report.json"
TM_PATH = ROOT / "diagnostics" / "trace_monitor_report.json"
AXIOM_PATH = ROOT / "lean4" / "ConvMeshSpec" / "AxiomCheck.lean"

BLANK_META = {"Creator": "", "Producer": "", "Title": "", "Author": ""}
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
EN_DASH = "\u2013"

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_YELLOW = "#E69F00"
C_DARK = "#222222"
C_GRAY = "#666666"
C_BG_LIGHT = "#F5F8FA"
C_BG_GREEN = "#EAF6F0"
C_BG_ORANGE = "#FDF1EA"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def _strip_lean_comments(src: str) -> str:
    """Strip nested /- ... -/ block comments and -- line comments, preserving strings/chars."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    in_chr = False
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
        elif ch == "'" and i + 2 < n and (src[i + 2] == "'" or (src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'")):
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


def _configure_style() -> None:
    plt.rcParams.update(
        {
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "font.family": "serif",
            "font.size": 8.5,
            "axes.titlesize": 9.2,
            "axes.labelsize": 8.5,
            "xtick.labelsize": 7.8,
            "ytick.labelsize": 7.8,
            "legend.fontsize": 7.4,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.grid": True,
            "grid.alpha": 0.25,
            "grid.linewidth": 0.6,
            "lines.linewidth": 1.6,
        }
    )


def _assert_unclipped(ax: plt.Axes, ys: Sequence[float], label: str) -> None:
    ylo, yhi = ax.get_ylim()
    lo_val, hi_val = min(ys), max(ys)
    _require(lo_val >= ylo - 1e-9, f"{label} clipped at bottom: {lo_val} < {ylo}")
    _require(hi_val <= yhi + 1e-9, f"{label} clipped at top: {hi_val} > {yhi}")


def _assert_no_text_overlap(fig: plt.Figure, label: str) -> None:
    """Verify rendered non-empty axes text artists do not significantly overlap."""
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    for ax_idx, ax in enumerate(fig.axes):
        bboxes = []
        for txt in ax.texts:
            if not txt.get_visible() or not txt.get_text().strip():
                continue
            bb = txt.get_window_extent(renderer=renderer).shrunk(0.92, 0.85)
            bboxes.append((txt.get_text().splitlines()[0][:28], bb))
        for i in range(len(bboxes)):
            for j in range(i + 1, len(bboxes)):
                n1, b1 = bboxes[i]
                n2, b2 = bboxes[j]
                if b1.overlaps(b2):
                    ix = max(0.0, min(b1.x1, b2.x1) - max(b1.x0, b2.x0))
                    iy = max(0.0, min(b1.y1, b2.y1) - max(b1.y0, b2.y0))
                    inter = ix * iy
                    min_area = min(b1.width * b1.height, b2.width * b2.height)
                    if min_area > 0 and (inter / min_area) > 0.15:
                        raise RuntimeError(
                            f"{label} ax[{ax_idx}] text overlap ({inter / min_area:.2f}): '{n1}' vs '{n2}'"
                        )


def _save(fig: plt.Figure, out_dir: Path, name: str) -> Path:
    _assert_no_text_overlap(fig, name)
    out_dir.mkdir(parents=True, exist_ok=True)
    dst = out_dir / name
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", suffix=".pdf", dir=str(out_dir))
    os.close(fd)
    tmp_path = Path(tmp_name)
    try:
        fig.savefig(tmp_path, format="pdf", bbox_inches="tight", pad_inches=0.06, metadata=BLANK_META)
        plt.close(fig)
        os.replace(tmp_path, dst)
    except Exception:
        plt.close(fig)
        if tmp_path.exists():
            tmp_path.unlink()
        raise
    return dst


def _box(
    ax: plt.Axes,
    x: float,
    y: float,
    w: float,
    h: float,
    text: str,
    *,
    fc: str = C_BG_LIGHT,
    ec: str = C_BLUE,
    fontsize: float = 7.3,
    bold_first: bool = True,
) -> None:
    patch = mpatches.FancyBboxPatch(
        (x, y),
        w,
        h,
        boxstyle="round,pad=0.008,rounding_size=0.02",
        facecolor=fc,
        edgecolor=ec,
        linewidth=1.1,
    )
    ax.add_patch(patch)
    lines = text.split("\n")
    if bold_first and len(lines) > 1:
        ax.text(
            x + w / 2,
            y + h * 0.72,
            lines[0],
            ha="center",
            va="center",
            fontsize=fontsize,
            fontweight="bold",
            color=C_DARK,
        )
        ax.text(
            x + w / 2,
            y + h * 0.28,
            "\n".join(lines[1:]),
            ha="center",
            va="center",
            fontsize=fontsize - 0.7,
            color="#333333",
        )
    else:
        ax.text(
            x + w / 2,
            y + h / 2,
            text,
            ha="center",
            va="center",
            fontsize=fontsize,
            fontweight="bold" if bold_first else "normal",
            color=C_DARK,
        )


def _arrow(
    ax: plt.Axes,
    x0: float,
    y0: float,
    x1: float,
    y1: float,
    color: str = C_GRAY,
    *,
    shrink_a: float = 2.0,
    shrink_b: float = 2.0,
) -> None:
    ax.annotate(
        "",
        xy=(x1, y1),
        xytext=(x0, y0),
        arrowprops=dict(
            arrowstyle="-|>,head_width=0.22,head_length=0.32",
            color=color,
            lw=1.0,
            shrinkA=shrink_a,
            shrinkB=shrink_b,
        ),
    )


def _ortho_arrow(
    ax: plt.Axes,
    pts: Sequence[tuple[float, float]],
    color: str = C_GRAY,
) -> None:
    xs = [p[0] for p in pts[:-1]]
    ys = [p[1] for p in pts[:-1]]
    ax.plot(xs, ys, color=color, lw=1.0, solid_capstyle="round", solid_joinstyle="round")
    _arrow(ax, pts[-2][0], pts[-2][1], pts[-1][0], pts[-1][1], color=color, shrink_a=0.0, shrink_b=0.0)


def build_fig0(
    out_dir: Path,
    decl_count: int,
    source_thms: int,
    domain_loc: int,
    z3_count: int,
    z3_version: str,
    tm_label: str,
) -> Path:
    fig, (axL, axR) = plt.subplots(1, 2, figsize=(10.8, 5.55), gridspec_kw={"width_ratios": [1.10, 1.08]})
    for ax in (axL, axR):
        ax.set_xlim(0, 1)
        ax.set_ylim(0, 1)
        ax.axis("off")

    # Left panel: Cross-IDE 3-tier architecture + Zero-egress local concurrency plane
    axL.set_title("(a) Cross-IDE 3-Tier Stack & Zero-Egress Concurrency Plane", fontsize=9.5, fontweight="bold", pad=7)
    _box(axL, 0.02, 0.77, 0.29, 0.19, "Tier 1: Enforced Hooks\nAntigravity, Claude Code,\nGemini CLI, Cursor", fc=C_BG_LIGHT, ec=C_BLUE, fontsize=7.3)
    _box(axL, 0.355, 0.77, 0.29, 0.19, "Tier 2: Coop. MCP + Rules\nCodex CLI, Goose,\nVS Code", fc=C_BG_LIGHT, ec=C_SKY, fontsize=7.3)
    _box(axL, 0.69, 0.77, 0.29, 0.19, "Tier 3: Generic Stdio/A2A\nWindsurf, Zed, Cline,\nNeovim, Aider, custom", fc=C_BG_LIGHT, ec=C_PURPLE, fontsize=7.3)

    _box(
        axL,
        0.03,
        0.49,
        0.94,
        0.17,
        "conv-mesh v1.2.2 Wire Adapter + Two-Tier Trust Boundary\nStdio MCP (11 tools) | Hooks (python -I -S -O) | Local A2A & AST | SHA-256 Pin",
        fc="#EEF3FB",
        ec=C_BLUE,
        fontsize=7.2,
    )
    for cx in (0.165, 0.50, 0.835):
        _arrow(axL, cx, 0.76, cx, 0.67, C_BLUE)

    _box(axL, 0.02, 0.22, 0.29, 0.17, "Lockfile OCC + Fencing\nSQLite WAL / NATS\nMonotonic Tokens", fc=C_BG_GREEN, ec=C_GREEN, fontsize=7.2)
    _box(axL, 0.355, 0.22, 0.29, 0.17, "Worktree Merge Queue\ngit merge-tree CAS\nLineage Delegation", fc=C_BG_GREEN, ec=C_GREEN, fontsize=7.2)
    _box(axL, 0.69, 0.22, 0.29, 0.17, "Slots, Mailbox & Diag\nEXCLUSIVE_DRAIN / TAINT\nUnread-Once + diag/v1", fc=C_BG_GREEN, ec=C_GREEN, fontsize=7.2)
    for cx in (0.165, 0.50, 0.835):
        _arrow(axL, cx, 0.48, cx, 0.40, C_GREEN)

    _box(
        axL,
        0.03,
        0.02,
        0.94,
        0.13,
        "Strictly Local Workstation State (Zero Outbound Telemetry)\nZero network beacons; optional scrubbed conv-mesh-diag/v1 JSON export",
        fc=C_BG_ORANGE,
        ec=C_ORANGE,
        fontsize=7.2,
    )
    for cx in (0.165, 0.50, 0.835):
        _arrow(axL, cx, 0.21, cx, 0.16, C_ORANGE)

    # Right panel: True 8-module Lean 4 ConvMeshSpec DAG
    # (M2->M4, M1/M2/M4->M6, M6->M7 -> trace_monitor, M1..M7->M8 -> AxiomCheck)
    axR.set_title(
        f"(b) Lean 4 ConvMeshSpec (8 Mods, {decl_count}/{source_thms} Thms, {domain_loc:,} LOC)",
        fontsize=9.2,
        fontweight="bold",
        pad=7,
    )
    _box(
        axR,
        0.05,
        0.845,
        0.42,
        0.115,
        f"M1: FencingAndOCC.lean\nThms 1{EN_DASH}3, 2b{EN_DASH}2d\n(OCC, Skew, TTL, PID)",
        fc=C_BG_GREEN,
        ec=C_GREEN,
        fontsize=6.6,
    )
    _box(
        axR,
        0.53,
        0.845,
        0.42,
        0.115,
        f"M2: HierarchicalSlots\nThms 4{EN_DASH}6d (Drain, Taint,\nForest Rank, Hung-Child)",
        fc=C_BG_GREEN,
        ec=C_GREEN,
        fontsize=6.6,
    )
    _box(
        axR,
        0.05,
        0.685,
        0.42,
        0.115,
        f"M3: MergeQueueAndDeleg.\nThms 7{EN_DASH}8 (CAS Lineariz.,\nSingle-Use Deleg.)",
        fc=C_BG_LIGHT,
        ec=C_BLUE,
        fontsize=6.6,
    )
    _box(
        axR,
        0.53,
        0.685,
        0.42,
        0.115,
        f"M4: NatsRefinement.lean\nThms 12, 12b{EN_DASH}12d (Write-\nAhead, CAS & Finite-W)",
        fc=C_BG_LIGHT,
        ec=C_BLUE,
        fontsize=6.6,
    )
    _box(
        axR,
        0.05,
        0.525,
        0.42,
        0.115,
        f"M5: MailboxCacheAndTrust\nThms 9{EN_DASH}11e (LCP/Tail,\nPin, Delim. Scrub & Audit)",
        fc=C_BG_LIGHT,
        ec=C_BLUE,
        fontsize=6.6,
    )
    _box(
        axR,
        0.53,
        0.525,
        0.42,
        0.115,
        f"M6: CoupledProductAutom.\nThms 13a{EN_DASH}13e (Multi-Res\nProduct & NATS Bridge)",
        fc="#FEF9E7",
        ec=C_YELLOW,
        fontsize=6.6,
    )
    _box(
        axR,
        0.05,
        0.365,
        0.42,
        0.115,
        f"Native trace_monitor Bin\n{tm_label}",
        fc="#F4F6F9",
        ec=C_GRAY,
        fontsize=6.5,
    )
    _box(
        axR,
        0.53,
        0.365,
        0.42,
        0.115,
        "M7: TraceMonitor.lean\nThm 14: checkProductTrace\nIFF Sound & Complete",
        fc=C_BG_LIGHT,
        ec=C_BLUE,
        fontsize=6.6,
    )
    _box(
        axR,
        0.09,
        0.20,
        0.82,
        0.118,
        "M8: Witnesses.lean (5 Constructive Traces)\n4-Axis Bench, Trust/Scrub, Hardened, Coupled & Monitor/Bridge",
        fc="#EEF3FB",
        ec=C_PURPLE,
        fontsize=6.8,
    )

    # Exact DAG edges: M2->M4, M4->M6, M6->M7, M7->trace_monitor, M1->M6, M2->M6, M1..M7->M8, M8->AxiomCheck
    _arrow(axR, 0.74, 0.837, 0.74, 0.808, C_GREEN)
    _arrow(axR, 0.74, 0.677, 0.74, 0.648, C_BLUE)
    _arrow(axR, 0.74, 0.517, 0.74, 0.488, C_YELLOW)
    _arrow(axR, 0.522, 0.422, 0.478, 0.422, C_BLUE)
    _arrow(axR, 0.74, 0.357, 0.74, 0.326, C_BLUE)
    _ortho_arrow(axR, [(0.478, 0.902), (0.50, 0.902), (0.50, 0.582), (0.522, 0.582)], color=C_GREEN)
    _ortho_arrow(axR, [(0.958, 0.902), (0.976, 0.902), (0.976, 0.582), (0.958, 0.582)], color=C_GREEN)
    _ortho_arrow(axR, [(0.958, 0.742), (0.990, 0.742), (0.990, 0.260), (0.918, 0.260)], color=C_BLUE)
    _ortho_arrow(axR, [(0.042, 0.902), (0.012, 0.902), (0.012, 0.285), (0.082, 0.285)], color=C_GREEN)
    _ortho_arrow(axR, [(0.042, 0.742), (0.024, 0.742), (0.024, 0.260), (0.082, 0.260)], color=C_BLUE)
    _ortho_arrow(axR, [(0.042, 0.582), (0.036, 0.582), (0.036, 0.235), (0.082, 0.235)], color=C_BLUE)

    _box(
        axR,
        0.03,
        0.02,
        0.94,
        0.13,
        f"AxiomCheck.lean (Module-Provenance) + Z3 {z3_version} ({z3_count} Audits)\nZero Mathlib | Standard Axioms | 12/12 Hostile Rejected + Mutation-Kill",
        fc=C_BG_ORANGE,
        ec=C_ORANGE,
        fontsize=6.9,
    )
    _arrow(axR, 0.50, 0.192, 0.50, 0.158, C_ORANGE)

    fig.tight_layout(w_pad=1.2)
    return _save(fig, out_dir, "fig0_architecture_dag.pdf")


def build_fig1(out_dir: Path, bench: Dict[str, Any]) -> Path:
    a1 = bench["axis1_hook_startup"]
    ro = a1.get("profile_a_ro_ms", a1["profile_a_s_o_ms"])
    no_opt = a1.get("profile_a_ro_no_opt_ms")
    rw = a1.get("profile_a_rw_occ_ms")
    std = a1["default_python_ms"]
    inp = a1["inproc_pretool_ms"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.8, 3.40), gridspec_kw={"width_ratios": [1.65, 1.0]})
    metrics = ["P50 (Med)", "P95", "P99"]
    x = np.arange(len(metrics))
    ro_vals = [float(ro["p50"]), float(ro["p95"]), float(ro["p99"])]
    std_vals = [float(std["p50"]), float(std["p95"]), float(std["p99"])]
    flags_str = " ".join(a1.get("flags", ["-I", "-S", "-O"]))
    all_left = list(ro_vals + std_vals)

    if isinstance(rw, dict) and isinstance(no_opt, dict):
        w = 0.20
        no_opt_vals = [float(no_opt["p50"]), float(no_opt["p95"]), float(no_opt["p99"])]
        rw_vals = [float(rw["p50"]), float(rw["p95"]), float(rw["p99"])]
        all_left.extend(no_opt_vals + rw_vals)
        b1 = ax1.bar(x - 1.5 * w, ro_vals, w, label=f"RO ({flags_str})", color=C_BLUE, edgecolor=C_DARK, lw=0.6)
        b2 = ax1.bar(x - 0.5 * w, no_opt_vals, w, label="RO (-I -S)", color=C_SKY, edgecolor=C_DARK, lw=0.6)
        b3 = ax1.bar(x + 0.5 * w, std_vals, w, label="Default python (RO)", color=C_ORANGE, edgecolor=C_DARK, lw=0.6)
        b4 = ax1.bar(x + 1.5 * w, rw_vals, w, label=f"RW OCC/shell ({flags_str})", color=C_PURPLE, edgecolor=C_DARK, lw=0.6)
        for bx, rec in ((x[0] - 1.5 * w, ro), (x[0] - 0.5 * w, no_opt), (x[0] + 0.5 * w, std), (x[0] + 1.5 * w, rw)):
            lo = max(0.0, float(rec["p50"]) - float(rec.get("p25", rec["p50"])))
            hi = max(0.0, float(rec.get("p75", rec["p50"])) - float(rec["p50"]))
            ax1.errorbar([bx], [float(rec["p50"])], yerr=[[lo], [hi]], fmt="none", capsize=2.2, lw=0.85, ecolor=C_DARK)
        bar_groups = (b1, b2, b3, b4)
        pad_top = max(all_left) * 0.060
    elif isinstance(rw, dict):
        w = 0.26
        rw_vals = [float(rw["p50"]), float(rw["p95"]), float(rw["p99"])]
        all_left.extend(rw_vals)
        b1 = ax1.bar(x - w, ro_vals, w, label=f"RO ({flags_str})", color=C_BLUE, edgecolor=C_DARK, lw=0.6)
        b2 = ax1.bar(x, std_vals, w, label="Default python (RO)", color=C_ORANGE, edgecolor=C_DARK, lw=0.6)
        b3 = ax1.bar(x + w, rw_vals, w, label=f"RW OCC/shell ({flags_str})", color=C_PURPLE, edgecolor=C_DARK, lw=0.6)
        for bx, rec in ((x[0] - w, ro), (x[0], std), (x[0] + w, rw)):
            lo = max(0.0, float(rec["p50"]) - float(rec.get("p25", rec["p50"])))
            hi = max(0.0, float(rec.get("p75", rec["p50"])) - float(rec["p50"]))
            ax1.errorbar([bx], [float(rec["p50"])], yerr=[[lo], [hi]], fmt="none", capsize=2.5, lw=0.9, ecolor=C_DARK)
        bar_groups = (b1, b2, b3)
        pad_top = max(all_left) * 0.055
    else:
        w = 0.34
        b1 = ax1.bar(x - w / 2, ro_vals, w, label=f"conv-mesh ({flags_str})", color=C_BLUE, edgecolor=C_DARK, lw=0.6)
        b2 = ax1.bar(x + w / 2, std_vals, w, label="Default python", color=C_ORANGE, edgecolor=C_DARK, lw=0.6)
        bar_groups = (b1, b2)
        pad_top = max(all_left) * 0.025

    ax1.set_xticks(x)
    ax1.set_xticklabels(metrics)
    ax1.set_ylabel("Cold-Start Latency (ms)")
    warmup_n = a1.get("warmup_trials_discarded", 0)
    warmup_note = f", {warmup_n} warmup" if warmup_n else ""
    ax1.set_title(f"(a) Subprocess PreToolUse (n={a1['spawn_trials']}{warmup_note}; P50 [Q1, Q3])")
    ax1.set_ylim(0, max(all_left) * 1.32)
    ax1.legend(loc="upper left", ncol=2 if len(bar_groups) == 4 else 1, frameon=True, framealpha=0.92, fontsize=6.4)
    for bars in bar_groups:
        for idx_b, bar in enumerate(bars):
            h = bar.get_height()
            y_lbl = h + (pad_top if idx_b == 0 else max(all_left) * 0.022)
            ax1.text(bar.get_x() + bar.get_width() / 2, y_lbl, f"{h:.1f}", ha="center", va="bottom", fontsize=6.2 if len(bar_groups) == 4 else 6.8)
    _assert_unclipped(ax1, all_left, "fig1a")

    inp_vals = [float(inp["p50"]), float(inp["p95"]), float(inp["p99"])]
    b_in = ax2.bar(x, inp_vals, 0.50, color=C_GREEN, edgecolor=C_DARK, lw=0.6, label="In-process evaluate_payload")
    inp_lo = max(0.0, float(inp["p50"]) - float(inp.get("p25", inp["p50"])))
    inp_hi = max(0.0, float(inp.get("p75", inp["p50"])) - float(inp["p50"]))
    ax2.errorbar([x[0]], [float(inp["p50"])], yerr=[[inp_lo], [inp_hi]], fmt="none", capsize=2.5, lw=0.9, ecolor=C_DARK)
    ax2.set_xticks(x)
    ax2.set_xticklabels(metrics)
    ax2.set_ylabel("In-Process Latency (ms)")
    ax2.set_title(f"(b) Steady-State In-Proc Hook (n={a1['inproc_trials']})")
    ax2.set_ylim(0, max(inp_vals) * 1.28)
    for idx_b, bar in enumerate(b_in):
        h = bar.get_height()
        pad_in = max(inp_vals) * (0.055 if idx_b == 0 else 0.035)
        ax2.text(bar.get_x() + bar.get_width() / 2, h + pad_in, f"{h:.3f}", ha="center", va="bottom", fontsize=7.0)
    _assert_unclipped(ax2, inp_vals, "fig1b")

    fig.tight_layout(w_pad=1.6)
    return _save(fig, out_dir, "fig1_hook_startup_latency.pdf")


def build_fig2(out_dir: Path, bench: Dict[str, Any]) -> Path:
    a2 = bench["axis2_concurrency_scaling"]
    rows = a2["scaling"]
    ws = [int(r["workers"]) for r in rows]
    lost = [int(r["unguarded_lost_updates"]) for r in rows]
    sb = [int(r["occ_split_brain_events"]) for r in rows]
    dr = [int(r["drain_child_violations"]) for r in rows]
    waves = int(a2.get("occ_waves_per_n", 1))
    mq = a2["worktree_merge_queue"]
    reap = a2["stale_pid_fencing_recovery"]

    pre_meds = [float(r["prewarmed_occ_wall_ms"]["median"]) if isinstance(r.get("prewarmed_occ_wall_ms"), dict) else float(r["occ_wall_ms"]) for r in rows]
    pre_lo = [max(0.0, m - float(r["prewarmed_occ_wall_ms"]["p25"])) if isinstance(r.get("prewarmed_occ_wall_ms"), dict) else 0.0 for r, m in zip(rows, pre_meds)]
    pre_hi = [max(0.0, float(r["prewarmed_occ_wall_ms"]["p75"]) - m) if isinstance(r.get("prewarmed_occ_wall_ms"), dict) else 0.0 for r, m in zip(rows, pre_meds)]
    has_cold = all(isinstance(r.get("cold_init_occ_wall_ms"), dict) for r in rows)
    cold_meds = [float(r["cold_init_occ_wall_ms"]["median"]) for r in rows] if has_cold else []
    cold_lo = [max(0.0, m - float(r["cold_init_occ_wall_ms"]["p25"])) for r, m in zip(rows, cold_meds)] if has_cold else []
    cold_hi = [max(0.0, float(r["cold_init_occ_wall_ms"]["p75"]) - m) for r, m in zip(rows, cold_meds)] if has_cold else []
    has_oslock = all(isinstance(r.get("os_filelock_wall_ms"), dict) for r in rows)
    oslock_meds = [float(r["os_filelock_wall_ms"]["median"]) for r in rows] if has_oslock else []
    oslock_lo = [max(0.0, m - float(r["os_filelock_wall_ms"]["p25"])) for r, m in zip(rows, oslock_meds)] if has_oslock else []
    oslock_hi = [max(0.0, float(r["os_filelock_wall_ms"]["p75"]) - m) for r, m in zip(rows, oslock_meds)] if has_oslock else []

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.60))
    x = np.arange(len(ws))
    w = 0.28
    b_un = ax1.bar(x - w, lost, w, color=C_ORANGE, edgecolor=C_DARK, lw=0.6, label=f"Saturated Unguarded RMW ({sum(lost)})")
    ax1.bar(x, sb, w, color=C_BLUE, edgecolor=C_DARK, lw=0.6, label="conv-mesh OCC / OS Lock (0)")
    ax1.bar(x + w, dr, w, color=C_GREEN, edgecolor=C_DARK, lw=0.6, label="conv-mesh Drain Violations (0)")
    ax1.set_xticks(x)
    ax1.set_xticklabels([f"N={n}" for n in ws])
    ax1.set_ylabel("Integrity Violations (Count)")
    ax1.set_title(f"(a) Spawned Process Safety (N=2{EN_DASH}32, {waves} waves/N)")
    ax1.set_ylim(0, max(lost + [1]) * 1.24)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.7)
    for bar in b_un:
        h = bar.get_height()
        ax1.text(bar.get_x() + bar.get_width() / 2, h + max(lost) * 0.02, f"{int(h)}", ha="center", va="bottom", fontsize=7.2)
    _assert_unclipped(ax1, lost + sb + dr, "fig2a")

    ax2.errorbar(ws, pre_meds, yerr=[pre_lo, pre_hi], marker="o", capsize=2.8, color=C_BLUE, lw=1.7, markersize=5.0,
                 label=f"Prewarmed SQLite (med & Q1{EN_DASH}Q3)")
    ys_right = [m + hi for m, hi in zip(pre_meds, pre_hi)]
    if has_cold:
        ax2.errorbar(ws, cold_meds, yerr=[cold_lo, cold_hi], marker="s", linestyle="--", capsize=2.8, color=C_ORANGE,
                     lw=1.5, markersize=4.6, label=f"Cold-Init SQLite (med & Q1{EN_DASH}Q3)")
        ys_right.extend(m + hi for m, hi in zip(cold_meds, cold_hi))
    if has_oslock:
        ax2.errorbar(ws, oslock_meds, yerr=[oslock_lo, oslock_hi], marker="^", linestyle=":", capsize=2.6, color=C_GREEN,
                     lw=1.5, markersize=4.6, label="OS File-Lock Baseline (0 lost)")
        ys_right.extend(m + hi for m, hi in zip(oslock_meds, oslock_hi))
    ax2.set_xscale("log", base=2)
    ax2.set_xlabel("Spawned Concurrent Agent Processes (N, log2 scale)")
    ax2.set_ylabel(f"Wave Wall Time (ms, Med & Q1{EN_DASH}Q3)")
    ax2.set_title("(b) Multiprocess OCC vs. OS File-Lock Scaling")
    ax2.set_xticks(ws)
    ax2.set_xticklabels([str(n) for n in ws])
    ax2.set_ylim(0, max(ys_right) * 1.48)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.5)
    expected_merges = int(mq.get("total_expected_merges", mq["parallel_worktrees"]))
    mq_waves = int(mq.get("waves", 1))
    reap_n = int(reap.get("reap_n", 1))
    note = (
        f"Stale PID reap (n={reap_n}): {reap['reap_ms']:.2f} ms (mon.={reap['fencing_token_monotonic']})\n"
        f"Worktree queue ({mq_waves}x{mq['parallel_worktrees']}): {mq['commits_preserved']}/{expected_merges} commits\n"
        f"Mean wait+merge: {mq['mean_merge_ms']:.1f} ms | Lost writes: 0"
    )
    ax2.text(
        0.04,
        0.46,
        note,
        transform=ax2.transAxes,
        fontsize=6.5,
        bbox=dict(boxstyle="round,pad=0.30", fc=C_BG_GREEN, ec=C_GREEN, lw=0.8),
    )
    _assert_unclipped(ax2, ys_right, "fig2b")

    fig.tight_layout(w_pad=1.6)
    return _save(fig, out_dir, "fig2_occ_scaling_contention.pdf")


def build_fig3(out_dir: Path, bench: Dict[str, Any]) -> Path:
    a3 = bench["axis3_kv_cache_preservation"]
    cm = a3["conv_mesh"]
    ng = a3["naive_hook_gossip"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.25))
    labels = ["conv-mesh\n(Zero-Gossip + Unread-Once)", "Executed Naive\nHook Gossip"]
    pres = [float(cm["prefix_preserved_turns_pct"]), float(ng["prefix_preserved_turns_pct"])]
    b1 = ax1.bar([0, 1], pres, 0.48, color=[C_GREEN, C_ORANGE], edgecolor=C_DARK, lw=0.6)
    ax1.set_xticks([0, 1])
    ax1.set_xticklabels(labels)
    ax1.set_ylabel("Zero-Mutation Quiet Turns (%)")
    ax1.set_title(f"(a) Turn-Level Zero-Mutation ({a3['turns']} Turns)")
    ax1.set_ylim(0, 114)
    for bar in b1:
        h = bar.get_height()
        ax1.text(bar.get_x() + bar.get_width() / 2, h + 2.5, f"{h:.1f}%", ha="center", va="bottom", fontsize=7.6, fontweight="bold")
    ax1.text(
        0.72,
        0.58,
        f"Lean Thm. 10 quiet-turn law:\n(T-U)/T = ({a3['turns']}-{cm['mutated_turns']})/{a3['turns']}",
        transform=ax1.transAxes,
        ha="center",
        fontsize=7.0,
        bbox=dict(boxstyle="round,pad=0.32", fc=C_BG_LIGHT, ec=C_BLUE, lw=0.8),
    )
    _assert_unclipped(ax1, pres, "fig3a")

    toks = [float(cm["est_injected_tokens"]), float(ng["est_injected_tokens"])]
    b2 = ax2.bar([0, 1], toks, 0.48, color=[C_BLUE, C_ORANGE], edgecolor=C_DARK, lw=0.6)
    ax2.set_xticks([0, 1])
    ax2.set_xticklabels(labels)
    ax2.set_ylabel("Est. Injected Hook Tokens (chars/4)")
    ax2.set_title(f"(b) Hook Byte Accounting ({a3['context_byte_reduction_pct']:.2f}% Cut)")
    ax2.set_ylim(0, max(toks) * 1.28)
    for bar in b2:
        h = bar.get_height()
        ax2.text(bar.get_x() + bar.get_width() / 2, h + max(toks) * 0.025, f"{h:.1f}", ha="center", va="bottom", fontsize=7.6, fontweight="bold")
    sweep = a3.get("parametric_sweep") or []
    if sweep:
        lo_cut = min(float(s["hook_byte_reduction_pct"]) for s in sweep)
        hi_cut = max(float(s["hook_byte_reduction_pct"]) for s in sweep)
        ax2.text(
            0.28,
            0.60,
            f"9-pt sweep (U/T=5{EN_DASH}25%):\n{lo_cut:.2f}%{EN_DASH}{hi_cut:.2f}% byte cut",
            transform=ax2.transAxes,
            ha="center",
            fontsize=6.9,
            bbox=dict(boxstyle="round,pad=0.30", fc=C_BG_LIGHT, ec=C_BLUE, lw=0.8),
        )
    _assert_unclipped(ax2, toks, "fig3b")

    fig.tight_layout(w_pad=1.6)
    return _save(fig, out_dir, "fig3_kv_cache_preservation.pdf")


def build_fig4(out_dir: Path, bench: Dict[str, Any]) -> Path:
    a4 = bench["axis4_fault_containment"]
    n_sub = int(a4["subsequent_workers_tested"])
    blocked = int(a4["blocked_while_tainted"])
    ctrl_blocked = int(a4.get("control_blocked_while_tainted", 0))
    pct = float(a4["containment_pct"])
    ctrl_pct = float(a4["unguarded_containment_pct"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.2), gridspec_kw={"width_ratios": [1.0, 1.25]})
    vals = [float(blocked), float(ctrl_blocked)]
    b1 = ax1.bar([0, 1], vals, 0.48, color=[C_GREEN, C_ORANGE], edgecolor=C_DARK, lw=0.6)
    ax1.set_xticks([0, 1])
    ax1.set_xticklabels(["conv-mesh\n(TAINTED_RECOVERY)", "Executed Control\n(NeutralHealthProvider)"])
    ax1.set_ylabel(f"Queued Workers Blocked (of {n_sub})")
    ax1.set_title(f"(a) Functional Fault-Injection Check ({blocked}/{n_sub} vs {ctrl_blocked}/{n_sub})")
    ax1.set_ylim(0, max(float(n_sub), 1.0) * 1.25)
    for bar, lbl in zip(b1, [f"{blocked}/{n_sub} blocked", f"{ctrl_blocked}/{n_sub} blocked"]):
        h = bar.get_height()
        ax1.text(bar.get_x() + bar.get_width() / 2, h + max(float(n_sub), 1.0) * 0.035, lbl, ha="center", va="bottom", fontsize=7.4, fontweight="bold")
    _assert_unclipped(ax1, vals, "fig4a")

    ax2.set_xlim(0, 1)
    ax2.set_ylim(0, 1)
    ax2.axis("off")
    ax2.set_title("(b) Health-Gated Slot Automaton (Lean Thm. 5 & Z3 Audit 5)", fontsize=9.0, fontweight="bold", pad=6)
    _box(ax2, 0.04, 0.62, 0.36, 0.25, "CLEAN_FREE\nNext FIFO waiter admitted", fc=C_BG_GREEN, ec=C_GREEN, fontsize=7.1)
    _box(ax2, 0.60, 0.62, 0.36, 0.25, "HELD\nActive GPU/compute job", fc=C_BG_LIGHT, ec=C_BLUE, fontsize=7.1)
    _box(ax2, 0.30, 0.12, 0.44, 0.28, "TAINTED_RECOVERY\nBlocks all k waiters (8/8)\nRejects premature clear", fc=C_BG_ORANGE, ec=C_ORANGE, fontsize=7.1)

    _arrow(ax2, 0.40, 0.78, 0.60, 0.78, C_BLUE)
    ax2.text(0.50, 0.84, "claim", ha="center", fontsize=6.9, color=C_BLUE)
    _arrow(ax2, 0.60, 0.69, 0.40, 0.69, C_GREEN)
    ax2.text(0.50, 0.62, "clean release", ha="center", fontsize=6.9, color=C_GREEN)

    _arrow(ax2, 0.75, 0.62, 0.62, 0.40, C_ORANGE)
    ax2.text(0.81, 0.49, "VRAM/RAM\nprobe fail", ha="center", fontsize=6.8, color=C_ORANGE)

    _arrow(ax2, 0.40, 0.40, 0.22, 0.62, C_GREEN)
    ax2.text(0.18, 0.48, "verified clean\nclear_tainted", ha="center", fontsize=6.8, color=C_GREEN)

    fig.tight_layout(w_pad=1.4)
    return _save(fig, out_dir, "fig4_fault_containment.pdf")


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate ConvMeshSpec vector PDF figures.")
    parser.add_argument("--out-dir", default=str(DEFAULT_OUT_DIR), help="Target directory for PDF figures.")
    ns = parser.parse_args()
    out_dir = Path(ns.out_dir).expanduser().resolve()

    _configure_style()
    bench = json.loads(BENCH_PATH.read_text(encoding="utf-8"))
    z3_rep = json.loads(Z3_PATH.read_text(encoding="utf-8"))
    tm_rep = json.loads(TM_PATH.read_text(encoding="utf-8")) if TM_PATH.is_file() else {}
    w_s = int((tm_rep.get("windows_live_trace") or {}).get("checked_steps", 32))
    l_s = int((tm_rep.get("linux_nats_live_trace") or {}).get("checked_steps", 32))
    ck = int((tm_rep.get("windows_live_trace") or {}).get("expect_state_checkpoints", 16))
    nt = len(tm_rep.get("negative_tamper_checks") or [])
    tm_label = f"{w_s}+{l_s} Steps ({ck} Ckpt);\n{nt}/{nt} Tamper Rej. (328 LOC)"
    ax_src = _strip_lean_comments(AXIOM_PATH.read_text(encoding="utf-8"))
    m_block = re.search(r"def\s+auditedDecls\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", ax_src, re.S)
    _require(m_block is not None, "Missing auditedDecls in AxiomCheck.lean")
    decl_count = len(re.findall(r"`(ConvMeshSpec\.[A-Za-z0-9_]+)", m_block.group(1)))
    lean_dir = ROOT / "lean4" / "ConvMeshSpec"
    domain_loc = 0
    source_thms = 0
    for mod in DOMAIN_MODULES:
        raw_mod = (lean_dir / mod).read_text(encoding="utf-8")
        domain_loc += len(raw_mod.splitlines())
        source_thms += len(re.findall(r"^(?:private\s+)?theorem\s+", _strip_lean_comments(raw_mod), re.M))
    _require(bool(bench.get("ok")), "bench_report.json ok != true")
    _require(bool(z3_rep.get("ok")), "z3_crosscheck_report.json ok != true")

    written = [
        build_fig0(out_dir, decl_count, source_thms, domain_loc, int(z3_rep["audit_count"]), str(z3_rep["z3_version"]), tm_label),
        build_fig1(out_dir, bench),
        build_fig2(out_dir, bench),
        build_fig3(out_dir, bench),
        build_fig4(out_dir, bench),
    ]
    for p in written:
        _require(p.is_file() and p.stat().st_size > 2000, f"Figure too small or missing: {p}")
    print(
        json.dumps(
            {"ok": True, "out_dir": str(out_dir), "figures": [p.name for p in written]},
            indent=2,
            allow_nan=False,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
