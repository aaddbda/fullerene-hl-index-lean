#!/usr/bin/env python3
"""Generate publication-grade vector figures for Track 7 manuscript."""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
FIG_DIR = ROOT / "paper" / "figures"

PHI_INV = (math.sqrt(5.0) - 1.0) / 2.0


def setup_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "axes.linewidth": 0.8,
        "lines.linewidth": 1.6,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def plot_fig1_census(gen: dict, ipr: dict, pc: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.25), constrained_layout=True)

    # Panel (a): Envelope R_max(n) and R_min(n) vs n for General Fullerenes, IPR Fullerenes, and Girth-5 Cubic Planar
    gn = [r["n"] for r in gen["per_n"]]
    g_rmax = [r["max_R"] for r in gen["per_n"]]
    g_rmin = [r["min_R"] for r in gen["per_n"]]

    in_ = [r["n"] for r in ipr["per_n"]]
    i_rmax = [r["max_R"] for r in ipr["per_n"]]
    i_rmin = [r["min_R"] for r in ipr["per_n"]]

    g5n = [r["n"] for r in pc["girth5_3conn"]["per_n"]]
    g5_rmax = [r["max_R"] for r in pc["girth5_3conn"]["per_n"]]

    ax1.fill_between(gn, g_rmin, g_rmax, color="#2b6cb0", alpha=0.14, label=r"General $C_n$ range ($1{,}456{,}598$ isomers)")
    ax1.plot(gn, g_rmax, color="#1a4e8a", marker="o", markersize=2.6, label=r"General $C_n$ max $R(C_n)$")
    ax1.plot(in_, i_rmax, color="#c05621", marker="s", markersize=2.6, linestyle="--", label=r"IPR $C_n$ max $R(C_n)$ ($578{,}806$ isomers)")
    ax1.plot(g5n, g5_rmax, color="#2f855a", marker="^", markersize=3.2, linestyle=":", label=r"Girth-5 planar cubic max ($n \leq 38$)")

    ax1.axhline(PHI_INV, color="#9b2c2c", linestyle="-.", linewidth=1.1, label=r"$\phi^{-1} = (\sqrt{5}-1)/2 \approx 0.6180$")
    ax1.axhline(1.0, color="#4a5568", linestyle="-", linewidth=0.9, alpha=0.75)
    ax1.text(20, 0.975, r"Subcubic bound $R = 1$", fontsize=7.8, color="#4a5568", ha="left", va="top")

    # Highlight the 5 global maximizers at phi^-1
    for n_star, lbl_y, dx in [(32, 0.655, -2), (44, 0.655, -1), (50, 0.688, 0), (60, 0.655, 2)]:
        ax1.scatter([n_star], [PHI_INV], color="#9b2c2c", s=34, zorder=6, edgecolor="white", linewidth=0.5)
        ax1.annotate(rf"$C_{{{n_star}}}$" if n_star != 60 else r"$I_h$-$\mathrm{C}_{60}$",
                     xy=(n_star, PHI_INV), xytext=(n_star + dx, lbl_y),
                     fontsize=7.3, color="#9b2c2c", ha="center")

    ax1.set_xlim(16, 144)
    ax1.set_ylim(-0.02, 1.05)
    ax1.set_xlabel(r"Number of vertices $n$")
    ax1.set_ylabel(r"HL-index $R(G) = \max\{|h_+(G)|,\, |h_-(G)|\}$")
    ax1.set_title(r"(a) Exact HL-Index Envelope Across Exhaustive Censuses")
    ax1.grid(True, linestyle="--", linewidth=0.4, alpha=0.45)
    ax1.legend(loc="upper right", bbox_to_anchor=(0.99, 0.94), frameon=True, framealpha=0.92)

    # Panel (b): Top-25 per-n extremal pairs (h+, h-) inside the chemical triangle
    g_pts_x = [r["best_R_meta"]["h_plus"] for r in gen["per_n"]]
    g_pts_y = [r["best_R_meta"]["h_minus"] for r in gen["per_n"]]
    i_pts_x = [r["best_R_meta"]["h_plus"] for r in ipr["per_n"]]
    i_pts_y = [r["best_R_meta"]["h_minus"] for r in ipr["per_n"]]
    poly_x = [r["h_plus"] for r in pc["polyhedra_3conn"]["top_30_R"]]
    poly_y = [r["h_minus"] for r in pc["polyhedra_3conn"]["top_30_R"]]

    # Draw chemical triangle boundary
    ax2.plot([-1, 1, 1, -1], [-1, -1, 1, -1], color="#4a5568", linewidth=1.0, linestyle="-", alpha=0.6, label="Chemical triangle")
    ax2.fill([-1, 1, 1], [-1, -1, 1], color="#edf2f7", alpha=0.55, zorder=0)
    ax2.axhline(0, color="#718096", linewidth=0.6, linestyle=":")
    ax2.axvline(0, color="#718096", linewidth=0.6, linestyle=":")

    ax2.scatter(poly_x, poly_y, c="#718096", marker="x", s=24, linewidths=0.9, label=r"3-conn. planar cubic (top 30, $n \leq 22$)", zorder=3)
    ax2.scatter(g_pts_x, g_pts_y, c="#1a4e8a", marker="o", s=26, alpha=0.85, label=r"General $C_n$ per-$n$ max-$R$ ($20 \leq n \leq 100$)", zorder=4)
    ax2.scatter(i_pts_x, i_pts_y, c="#c05621", marker="s", s=20, alpha=0.8, label=r"IPR $C_n$ per-$n$ max-$R$ ($60 \leq n \leq 140$)", zorder=5)
    # Mark K4, Petersen, C20, Ih-C60
    ax2.scatter([-1.0], [-1.0], color="#2d3748", s=40, zorder=6)
    ax2.annotate(r"$K_4$", xy=(-1.0, -1.0), xytext=(-0.92, -0.84), fontsize=7.6)
    ax2.scatter([0.0], [0.0], color="#1a4e8a", s=34, zorder=6)
    ax2.annotate(r"$C_{20}$", xy=(0.0, 0.0), xytext=(-0.16, 0.06), fontsize=7.5)
    ax2.scatter([PHI_INV], [-0.138564], color="#9b2c2c", s=42, zorder=7)
    ax2.annotate(r"$I_h$-$\mathrm{C}_{60}$", xy=(PHI_INV, -0.138564), xytext=(0.64, -0.27), fontsize=7.6, color="#9b2c2c")

    ax2.set_xlim(-1.08, 1.08)
    ax2.set_ylim(-1.08, 0.72)
    ax2.set_xlabel(r"Upper median eigenvalue $h_+(G)$")
    ax2.set_ylabel(r"Lower median eigenvalue $h_-(G)$")
    ax2.set_title(r"(b) Extremal HOMO–LUMO Coordinates in Chemical Triangle")
    ax2.grid(True, linestyle="--", linewidth=0.4, alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.5)

    out = FIG_DIR / "fig1_fullerene_homolumo_census.pdf"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"Wrote {out.name}")


def plot_fig2_nanotubes(nt: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), constrained_layout=True)

    styles = {
        "(5,0) zigzag": {"color": "#9b2c2c", "marker": "o", "ls": "-"},
        "(10,0) zigzag (IPR)": {"color": "#c05621", "marker": "s", "ls": "-"},
        "(6,0) zigzag": {"color": "#1a4e8a", "marker": "^", "ls": "--"},
        "(5,5) armchair (IPR)": {"color": "#2f855a", "marker": "D", "ls": "--"},
    }

    for fam in nt["families"]:
        name = fam["name"]
        st = styles[name]
        ns = np.array([p["n"] for p in fam["points"]], dtype=float)
        Rs = np.array([p["R"] for p in fam["points"]], dtype=float)
        ax1.plot(ns, Rs, color=st["color"], marker=st["marker"], markersize=3.8,
                 linestyle=st["ls"], label=name)
        if not fam["metallic"]:
            edge = fam["bloch_band_edge"]
            ax1.axhline(edge, color=st["color"], linestyle=":", linewidth=0.9, alpha=0.7)
            if "(5,0)" in name:
                ax1.axhline(0.2884561185, color="#9b2c2c", linestyle="-.", linewidth=0.9, alpha=0.55)
                ax1.text(1960, 0.394, r"$\gamma_{5,0} = \phi^{-2} \approx 0.3820$", fontsize=7.2, color="#9b2c2c", ha="right")
                ax1.text(1960, 0.299, r"cap state $\approx 0.2885$", fontsize=7.2, color="#9b2c2c", ha="right")
            elif "(10,0)" in name:
                ax1.text(1960, 0.145, r"$\gamma_{10,0} \approx 0.1756$", fontsize=7.2, color="#c05621", ha="right")

    ax1.set_xlim(0, 2060)
    ax1.set_ylim(-0.02, 0.66)
    ax1.set_xlabel(r"Fullerene order $n$")
    ax1.set_ylabel(r"HL-index $R(C_n)$")
    ax1.set_title(r"(a) Metallic vs. Semiconducting Capped Nanotubes")
    ax1.grid(True, linestyle="--", linewidth=0.4, alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): Log-log convergence rate |R(C_n) - R_inf| vs n
    for fam in nt["families"]:
        name = fam["name"]
        st = styles[name]
        ns = np.array([p["n"] for p in fam["points"]], dtype=float)
        Rs = np.array([p["R"] for p in fam["points"]], dtype=float)
        if fam["metallic"]:
            target = 0.0
            lbl = f"{name} (to $0$)"
        elif "(5,0)" in name:
            target = 0.288456118518
            lbl = f"{name} (to cap state)"
        else:
            target = fam["bloch_band_edge"]
            lbl = rf"{name} (to $\gamma_{{10,0}}$)"
        err = np.abs(Rs - target)
        mask = (ns >= 100) & (err > 1e-10)
        if np.any(mask):
            ax2.loglog(ns[mask], err[mask], color=st["color"], marker=st["marker"],
                       markersize=3.8, linestyle=st["ls"], label=lbl)

    ref_n = np.array([120.0, 2000.0])
    ax2.loglog(ref_n, 40.0 / ref_n, color="#4a5568", linestyle=":", linewidth=1.1, label=r"$O(n^{-1})$ reference")
    ax2.loglog(ref_n, 180.0 / (ref_n ** 1.4), color="#718096", linestyle="-.", linewidth=0.9, label=r"$O(n^{-1.4})$ guide")

    ax2.set_xlabel(r"Fullerene order $n$")
    ax2.set_ylabel(r"Convergence residual $|R(C_n) - R_\infty|$")
    ax2.set_title(r"(b) Asymptotic Decay Rate ($n \geq 100$)")
    ax2.grid(True, which="both", linestyle="--", linewidth=0.35, alpha=0.45)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.5)

    out = FIG_DIR / "fig2_nanotube_dichotomy.pdf"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"Wrote {out.name}")


def main() -> int:
    setup_style()
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    gen = json.loads((RESULTS / "fullerenes_general_n20_100.json").read_text(encoding="utf-8"))
    ipr = json.loads((RESULTS / "fullerenes_ipr_n60_140.json").read_text(encoding="utf-8"))
    pc = json.loads((RESULTS / "planar_cubic_comparison.json").read_text(encoding="utf-8"))
    nt = json.loads((RESULTS / "nanotube_asymptotics.json").read_text(encoding="utf-8"))
    plot_fig1_census(gen, ipr, pc)
    plot_fig2_nanotubes(nt)
    return 0


if __name__ == "__main__":
    sys.exit(main())
