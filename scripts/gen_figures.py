#!/usr/bin/env python3
"""Generate crisp vector PDF figures for the ABKZ Conjecture 3.5 disproof paper."""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Arc

ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
SUMMARY_PATH = ROOT / "verification_summary.json"

# Okabe-Ito colorblind-safe palette
BLUE = "#0072B2"
VERMILION = "#D55E00"
TEAL = "#009E73"
ORANGE = "#E69F00"
PURPLE = "#CC79A7"
SLATE = "#4A5568"
LIGHT_GRAY = "#E2E8F0"
DARK = "#1A202C"


def _draw_node(ax: plt.Axes, x: float, y: float, label: str = "", r: float = 0.085,
               fc: str = "white", ec: str = DARK, lw: float = 1.6, fs: int = 9) -> None:
    circ = plt.Circle((x, y), r, facecolor=fc, edgecolor=ec, linewidth=lw, zorder=5)
    ax.add_patch(circ)
    if label:
        ax.text(x, y, label, ha="center", va="center", fontsize=fs,
                fontweight="bold", color=DARK, zorder=6)


def _draw_curved_edge(ax: plt.Axes, p1: tuple[float, float], p2: tuple[float, float],
                      rad: float, color: str, lw: float = 2.2, ls: str = "-",
                      label: str = "", label_offset: tuple[float, float] = (0.0, 0.0),
                      label_color: str | None = None, fs: int = 8.5) -> None:
    arrow = FancyArrowPatch(
        p1, p2,
        connectionstyle=f"arc3,rad={rad}",
        arrowstyle="-",
        linewidth=lw,
        linestyle=ls,
        color=color,
        zorder=2,
        mutation_scale=1,
    )
    ax.add_patch(arrow)
    if label:
        mx = 0.5 * (p1[0] + p2[0]) + label_offset[0]
        my = 0.5 * (p1[1] + p2[1]) + label_offset[1]
        ax.text(mx, my, label, ha="center", va="center", fontsize=fs,
                color=label_color or color, fontweight="bold",
                bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.92),
                zorder=7)


def make_counterexample_figure() -> None:
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.65),
                             gridspec_kw={"width_ratios": [1.05, 1.15, 1.05]})
    fig.subplots_adjust(left=0.02, right=0.98, top=0.84, bottom=0.12, wspace=0.14)

    # Panel (a): K_4 with unique (P4, P4) decomposition (C1, D1)
    ax = axes[0]
    ax.set_xlim(-0.35, 2.35)
    ax.set_ylim(-0.38, 2.22)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(r"(a) $K_4$ edges in $\mathcal{P}$ with $(C_1, D_1)$",
                 fontsize=10.5, fontweight="bold", color=DARK, pad=10)

    pos = {0: (0.2, 1.65), 1: (1.8, 1.65), 2: (0.2, 0.25), 3: (1.8, 0.25)}
    # T1 = {q1=(0,1), a=(0,2), q2=(2,3)} in BLUE solid
    _draw_curved_edge(ax, pos[0], pos[1], 0.0, BLUE, lw=3.0, label=r"$q_1$", label_offset=(0.0, 0.17))
    _draw_curved_edge(ax, pos[0], pos[2], 0.0, BLUE, lw=3.0, label=r"$a$", label_offset=(-0.18, 0.0))
    _draw_curved_edge(ax, pos[2], pos[3], 0.0, BLUE, lw=3.0, label=r"$q_2$", label_offset=(0.0, -0.18))
    # T2 = {b=(1,3), c=(1,2), d=(0,3)} in VERMILION dashed
    _draw_curved_edge(ax, pos[1], pos[3], 0.0, VERMILION, lw=2.6, ls=(0, (4, 2.2)), label=r"$b$", label_offset=(0.18, 0.0))
    _draw_curved_edge(ax, pos[1], pos[2], 0.0, VERMILION, lw=2.6, ls=(0, (4, 2.2)), label=r"$c$", label_offset=(-0.23, -0.18))
    _draw_curved_edge(ax, pos[0], pos[3], 0.0, VERMILION, lw=2.6, ls=(0, (4, 2.2)), label=r"$d$", label_offset=(0.23, -0.18))

    for v, (x, y) in pos.items():
        _draw_node(ax, x, y, str(v), r=0.145, fc="#F7FAFC", ec=DARK, lw=1.6, fs=9)

    # Coloops box below
    box = FancyBboxPatch((-0.18, -0.34), 2.36, 0.30, boxstyle="round,pad=0.04,rounding_size=0.06",
                         facecolor="#EBF4FF", edgecolor=BLUE, linewidth=1.2)
    ax.add_patch(box)
    ax.text(1.0, -0.19, r"Coloops $p_1, p_2 \in C_1$  ($|C_1|=5, |D_1|=3$)",
            ha="center", va="center", fontsize=7.6, color=BLUE, fontweight="bold")

    # Legend line at bottom of panel (a)
    ax.plot([], [], color=BLUE, lw=3.0, label=r"$C_1 \in \mathcal{D}$")
    ax.plot([], [], color=VERMILION, lw=2.6, ls=(0, (4, 2.2)), label=r"$D_1 \in \mathcal{D}$")
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.04), ncol=2, frameon=False,
              fontsize=8.2, handlelength=2.2)

    # Panel (b): G_Q (3 dipoles + 2 bridges) and H (secondary graphic realization)
    ax = axes[1]
    ax.set_xlim(-0.15, 2.65)
    ax.set_ylim(-0.38, 2.22)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(r"(b) Graphic matroids $G_{\mathcal{Q}}$ and $H$",
                 fontsize=10.5, fontweight="bold", color=DARK, pad=10)

    # Top half: G_Q (3 dipoles + 2 bridges)
    ax.text(1.25, 2.02, r"$G_{\mathcal{Q}}$ (10 vertices, 3 dipoles + 2 bridges)",
            ha="center", va="center", fontsize=8.1, color=SLATE, fontweight="bold")
    dipoles = [
        ((0.05, 1.52), (0.85, 1.52), r"$p_1$", BLUE, r"$c$", VERMILION),
        ((1.05, 1.52), (1.85, 1.52), r"$p_2$", BLUE, r"$d$", VERMILION),
        ((2.05, 1.52), (2.55, 1.52), "", BLUE, "", VERMILION),
    ]
    # Re-lay out cleanly: 3 dipoles in row 1, 2 bridges in row 2
    dip_coords = [
        ((0.05, 1.48), (0.72, 1.48), r"$p_1$", BLUE, r"$c$", VERMILION),
        ((0.92, 1.48), (1.59, 1.48), r"$p_2$", BLUE, r"$d$", VERMILION),
        ((1.79, 1.48), (2.46, 1.48), r"$a$", BLUE, r"$b$", VERMILION),
    ]
    for p1, p2, l1, c1, l2, c2 in dip_coords:
        _draw_curved_edge(ax, p1, p2, -0.42, c1, lw=2.3, label=l1, label_offset=(0.0, 0.19), fs=8.0)
        _draw_curved_edge(ax, p1, p2, 0.42, c2, lw=2.1, ls=(0, (3.5, 2.0)), label=l2, label_offset=(0.0, -0.19), fs=8.0)
        _draw_node(ax, p1[0], p1[1], r=0.065)
        _draw_node(ax, p2[0], p2[1], r=0.065)

    # Bridges q1, q2
    b1a, b1b = (0.28, 1.00), (0.98, 1.00)
    b2a, b2b = (1.52, 1.00), (2.22, 1.00)
    _draw_curved_edge(ax, b1a, b1b, 0.0, BLUE, lw=2.5, label=r"$q_1$", label_offset=(0.0, 0.13), fs=8.0)
    _draw_curved_edge(ax, b2a, b2b, 0.0, BLUE, lw=2.5, label=r"$q_2$", label_offset=(0.0, 0.13), fs=8.0)
    for pt in (b1a, b1b, b2a, b2b):
        _draw_node(ax, pt[0], pt[1], r=0.065)

    # Divider
    ax.plot([0.05, 2.45], [0.76, 0.76], color=LIGHT_GRAY, lw=1.2)

    # Bottom half: Secondary graph H (for Q_H)
    ax.text(1.25, 0.62, r"$H$ for $\mathcal{Q}_H = U_{2,2}(\{q_1,q_2\}) \oplus M(H)$",
            ha="center", va="center", fontsize=8.1, color=SLATE, fontweight="bold")
    hv = {0: (0.22, 0.12), 1: (0.95, 0.44), 2: (1.55, 0.08), 3: (0.95, -0.22)}
    _draw_curved_edge(ax, hv[0], hv[1], 0.0, BLUE, lw=2.2, label=r"$p_1$", label_offset=(-0.10, 0.12), fs=7.8)
    _draw_curved_edge(ax, hv[0], hv[2], 0.0, VERMILION, lw=2.0, ls=(0, (3.5, 2.0)), label=r"$c$", label_offset=(-0.05, 0.11), fs=7.8)
    _draw_curved_edge(ax, hv[0], hv[3], 0.0, BLUE, lw=2.2, label=r"$p_2$", label_offset=(-0.10, -0.11), fs=7.8)
    _draw_curved_edge(ax, hv[2], hv[3], 0.0, VERMILION, lw=2.0, ls=(0, (3.5, 2.0)), label=r"$d$", label_offset=(0.11, -0.10), fs=7.8)
    _draw_curved_edge(ax, hv[1], hv[2], -0.34, BLUE, lw=2.2, label=r"$a$", label_offset=(0.12, 0.13), fs=7.8)
    _draw_curved_edge(ax, hv[1], hv[2], 0.30, VERMILION, lw=2.0, ls=(0, (3.5, 2.0)), label=r"$b$", label_offset=(-0.09, -0.09), fs=7.8)
    for k, (x, y) in hv.items():
        _draw_node(ax, x, y, str(k), r=0.095, fc="#F7FAFC", fs=7.5)
    ax.text(2.12, 0.12, "coloops\n" + r"$q_1, q_2 \in C_1$",
            ha="center", va="center", fontsize=7.6, color=BLUE, fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.22", fc="#EBF4FF", ec=BLUE, lw=0.9))

    # Panel (c): The ONLY two unordered covering pairs in D x D
    ax = axes[2]
    ax.set_xlim(-0.2, 8.2)
    ax.set_ylim(-0.6, 3.6)
    ax.axis("off")
    ax.set_title(r"(c) All covering pairs in $\mathcal{D} \times \mathcal{D}$",
                 fontsize=10.5, fontweight="bold", color=DARK, pad=10)

    names = [r"$p_1$", r"$p_2$", r"$q_1$", r"$a$", r"$q_2$", r"$b$", r"$c$", r"$d$"]
    parts_lbl = ["0", "1", "2", "3", "4", "3", "0", "1"]

    # Column headers
    for i, nm in enumerate(names):
        ax.text(i + 0.5, 2.86, nm, ha="center", va="center", fontsize=8.8, fontweight="bold", color=DARK)
        ax.text(i + 0.5, 2.50, parts_lbl[i], ha="center", va="center", fontsize=7.2, color=SLATE)
    ax.text(-0.18, 2.50, "part", ha="right", va="center", fontsize=6.7, color=SLATE, style="italic")

    pair1 = {0, 1, 2, 3, 4}  # C1
    pair2 = {0, 1, 2, 4, 5}  # C2
    for row_idx, (label, cset) in enumerate([(r"$(C_1, D_1)$", pair1), (r"$(C_2, D_2)$", pair2)]):
        y = 1.65 - row_idx * 1.12
        ax.text(4.0, y + 0.56, label + r"   sizes $(5, 3)$, gap $2$",
                ha="center", va="center", fontsize=8.2, fontweight="bold", color=DARK)
        for i in range(8):
            in_c = i in cset
            fc = BLUE if in_c else VERMILION
            txt = "C" if in_c else "D"
            rect = FancyBboxPatch((i + 0.08, y - 0.14), 0.84, 0.52,
                                  boxstyle="round,pad=0.02,rounding_size=0.09",
                                  facecolor=fc, edgecolor="white", linewidth=1.2)
            ax.add_patch(rect)
            ax.text(i + 0.5, y + 0.12, txt, ha="center", va="center",
                    fontsize=9.0, fontweight="bold", color="white")

    # Z_2 arrow annotation between rows
    arr = FancyArrowPatch((8.04, 1.72), (8.04, 0.65), connectionstyle="arc3,rad=-0.28",
                          arrowstyle="<->", mutation_scale=10, color=TEAL, lw=1.6)
    ax.add_patch(arr)
    ax.text(8.08, 1.18, r"$\mathbb{Z}_2$", ha="left", va="center",
            fontsize=8.2, fontweight="bold", color=TEAL)

    ax.text(4.0, -0.22,
            "Out of all 7,225 ordered pairs in $\\mathcal{D} \\times \\mathcal{D}$:\n"
            "only these 2 unordered pairs cover $V$; 0 balanced pairs exist.",
            ha="center", va="center", fontsize=7.6, color=SLATE,
            bbox=dict(boxstyle="round,pad=0.28", fc="#FFF5F5", ec=VERMILION, lw=0.9))

    out = PAPER_DIR / "fig_counterexample.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print(f"Wrote {out}")


def make_distribution_figure() -> None:
    summary = json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
    counts_D = summary["D_counts_by_size"]
    counts_DH = summary["DH_counts_by_size"]

    fig, axes = plt.subplots(1, 2, figsize=(9.4, 3.35),
                             gridspec_kw={"width_ratios": [1.35, 1.0]})
    fig.subplots_adjust(left=0.07, right=0.97, top=0.84, bottom=0.19, wspace=0.28)

    # Panel (a): Independent set counts by cardinality
    ax = axes[0]
    ks = list(range(9))
    w = 0.36
    b1 = ax.bar([k - w / 2 for k in ks], counts_D, width=w, color=BLUE, label=r"$\mathcal{D} = \mathcal{P} \cap \mathcal{Q}$ (total 85)")
    b2 = ax.bar([k + w / 2 for k in ks], counts_DH, width=w, color=TEAL, alpha=0.88, label=r"$\mathcal{D}_H = \mathcal{P} \cap \mathcal{Q}_H$ (total 108)")
    for bars, col in ((b1, BLUE), (b2, TEAL)):
        for bar in bars:
            h = int(bar.get_height())
            if h > 0:
                ax.text(bar.get_x() + bar.get_width() / 2, h + 0.9, str(h),
                        ha="center", va="bottom", fontsize=7.0, color=col, fontweight="bold")
    ax.set_xticks(ks)
    ax.set_xlabel(r"Cardinality $|I|$", fontsize=9.2, color=DARK)
    ax.set_ylabel("Number of independent sets", fontsize=9.2, color=DARK)
    ax.set_title(r"(a) Size distribution of $\mathcal{D}$ and $\mathcal{D}_H$ ($|V|=8$)",
                 fontsize=10.0, fontweight="bold", color=DARK, pad=9)
    ax.set_ylim(0, 52)
    ax.grid(axis="y", linestyle=":", color=LIGHT_GRAY, lw=1.0)
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(frameon=False, fontsize=8.0, loc="upper right")

    # Panel (b): Minimum covering imbalance and negative controls
    ax = axes[1]
    labels = [
        r"$\mathcal{D}$" + "\n" + r"($\mathcal{P} \cap \mathcal{Q}$)",
        r"$\mathcal{D}_H$" + "\n" + r"($\mathcal{P} \cap \mathcal{Q}_H$)",
        r"$\mathcal{Q} \setminus \{a,b\}$" + "\n(relaxed)",
        r"$\mathcal{Q} \setminus \{p_1,c\}$" + "\n(relaxed)",
    ]
    vals = [2, 2, 0, 0]
    colors = [VERMILION, VERMILION, TEAL, TEAL]
    x = list(range(len(labels)))
    bars = ax.bar(x, vals, width=0.58, color=colors, edgecolor="white", linewidth=1.0)
    ax.axhline(1.0, color=DARK, linestyle="--", lw=1.3, label=r"Conjecture 3.5 bound ($\leq 1$)")
    for i, v in enumerate(vals):
        tag = f"gap = {v}\n(5,3)" if v == 2 else f"gap = {v}\n(4,4)"
        ax.text(i, v + 0.08, tag, ha="center", va="bottom",
                fontsize=7.6, fontweight="bold", color=colors[i])
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=7.6, color=DARK)
    ax.set_ylim(0, 2.75)
    ax.set_yticks([0, 1, 2])
    ax.set_ylabel(r"Minimum $||C'| - |D'||$", fontsize=9.2, color=DARK)
    ax.set_title("(b) Disproof vs. single-pair relaxations",
                 fontsize=10.0, fontweight="bold", color=DARK, pad=9)
    ax.grid(axis="y", linestyle=":", color=LIGHT_GRAY, lw=1.0)
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(frameon=False, fontsize=7.8, loc="upper right")

    out = PAPER_DIR / "fig_distribution.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print(f"Wrote {out}")


def main() -> None:
    PAPER_DIR.mkdir(parents=True, exist_ok=True)
    make_counterexample_figure()
    make_distribution_figure()


if __name__ == "__main__":
    main()
