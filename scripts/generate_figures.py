"""
Generate 3 publication-grade 300-DPI figures for Paper 130:
  fig1_fredman_extremality_and_bad_rounds.png
  fig2_polylog_blowup_vs_geometric_horizon.png
  fig3_boruvka_compression_and_graph_certificates.png
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1():
    c4 = json.loads((CERT_DIR / "cert04_pairwise_fredman_extremal_table.json").read_text())
    c1 = json.loads((CERT_DIR / "cert01_sharp_bad_round_ceiling.json").read_text())

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    ns = [r["n"] for r in c4["rows"]]
    m_ex = [r["exact_M_n_2"] for r in c4["rows"]]
    fred = [r["fredman_bound"] for r in c4["rows"]]
    ratios = [m / f for m, f in zip(m_ex, fred)]

    ax1.plot(ns, fred, "s--", color="#4a5568", ms=4.0, lw=1.4, label=r"Fredman ceiling $\binom{n+1}{2}$")
    ax1.plot(ns, m_ex, "o-", color="#1d4ed8", ms=4.2, lw=1.8, label=r"Exact $M(n,2) = \lfloor(n^2+n+2)/3\rfloor$")
    ax1.fill_between(ns, m_ex, fred, color="#93c5fd", alpha=0.28, label=r"Strict $1/3$ asymptotic slack")
    ax1.set_title(r"(a) Exact Pairwise Fredman Extremality ($m = 2$)")
    ax1.set_xlabel(r"Ground-set size $n$")
    ax1.set_ylabel("Distinct maxima vectors")
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax1.annotate(r"$\lim_{n\to\infty}\frac{M(n,2)}{\binom{n+1}{2}} = \frac{2}{3}$",
                 xy=(18, m_ex[15]), xytext=(10.5, 200),
                 arrowprops=dict(arrowstyle="->", color="#1d4ed8", lw=1.0),
                 fontsize=8.8, color="#1e3a8a", bbox=dict(boxstyle="round,pad=0.25", fc="#eff6ff", ec="#93c5fd"))

    ts = np.arange(1, 9)
    sharp_frac = (2 * ts - 1) / (ts ** 2)
    kps_frac = 2.0 / ts
    ax2.plot(ts, kps_frac, "s--", color="#b91c1c", ms=4.8, lw=1.5, label=r"KPS TR26-339 bound $2/t$")
    ax2.plot(ts, sharp_frac, "o-", color="#047857", ms=5.0, lw=1.9, label=r"Sharp ceiling $(2t-1)/t^2$ (attained)")
    # Highlight exhaustively verified t = 1..5
    t_cert = [r["t"] for r in c1["cases"]]
    y_cert = [r["exact_max_bad_rounds"] / r["total_rounds"] for r in c1["cases"]]
    ax2.scatter(t_cert, y_cert, s=55, facecolors="none", edgecolors="#065f46", linewidths=1.5,
                zorder=5, label=r"Exhaustive check ($t \leq 5$)")
    ax2.set_title(r"(b) Bad-Round Fraction: Exact $(2t-1)/t^2$ vs. $2/t$")
    ax2.set_xlabel(r"Block parameter $t$ ($t^2$ rounds)")
    ax2.set_ylabel("Max bad-round fraction")
    ax2.set_ylim(0, 1.35)
    ax2.set_xticks(ts)
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)
    ax2.annotate(r"$t=1$: $2t=2 > t^2=1$" + "\n" + r"vs. exact $2t-1=1$",
                 xy=(1, 1.0), xytext=(1.55, 0.20),
                 arrowprops=dict(arrowstyle="->", color="#047857", lw=1.1, connectionstyle="arc3,rad=-0.18"),
                 fontsize=8.1, color="#065f46", bbox=dict(boxstyle="round,pad=0.25", fc="#ecfdf5", ec="#6ee7b7"))

    fig.tight_layout(pad=1.2)
    fig.savefig(FIG_DIR / "fig1_fredman_extremality_and_bad_rounds.png", dpi=300)
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    # (a) Term-by-term blowup at depth d = 1..40: use Python float to prevent int64 overflow!
    ds = [float(d) for d in range(1, 41)]
    kps_msf = np.array([(d ** 21) / (4.0 ** (d - 1)) for d in ds])
    kps_adm = np.array([max(1e-12, (d - 1.0) * (d ** 19.5) / (2.0 ** (d - 1))) for d in ds])
    geom_msf = np.array([((1.30 ** 7) / 32.0) ** (d - 1) for d in ds])
    geom_adm = np.array([max(1e-12, (d - 1.0) * (((1.30 ** 6.5) / math.sqrt(32.0)) ** (d - 1))) for d in ds])

    ax1.semilogy(ds[1:], kps_adm[1:], "-", color="#991b1b", lw=1.9, label=r"KPS $(d-1)d^{19.5}/2^{d-1}$ (sum $5.66\times 10^{22}$)")
    ax1.semilogy(ds, kps_msf, "--", color="#dc2626", lw=1.7, label=r"KPS $d^{21}/4^{d-1}$ (sum $1.55\times 10^{17}$)")
    ax1.semilogy(ds[1:], geom_adm[1:], "-", color="#1d4ed8", lw=1.9, label=r"Geom. $(32,1.30)$ adm. term (bounded)")
    ax1.semilogy(ds, geom_msf, "--", color="#059669", lw=1.7, label=r"Geom. $(32,1.30)$ MSF term (sum $1.24$)")
    ax1.set_title("(a) Per-Level Recursion Terms: Polynomial Blowup vs. Geometric")
    ax1.set_xlabel(r"Recursion depth $d$")
    ax1.set_ylabel("Per-level term magnitude (log scale)")
    ax1.set_ylim(1e-8, 1e25)
    ax1.grid(True, which="major", alpha=0.28, ls=":")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=7.4)

    # (b) Critical stability domain 1 < rho < kappa^(1/13) vs MSF boundary kappa^(1/7)
    kappas = np.linspace(2, 64, 300)
    rho_adm_crit = kappas ** (1.0 / 13.0)
    rho_msf_crit = kappas ** (1.0 / 7.0)

    ax2.plot(kappas, rho_msf_crit, "--", color="#64748b", lw=1.5, label=r"MSF boundary $\rho = \kappa^{1/7}$")
    ax2.plot(kappas, rho_adm_crit, "-", color="#1d4ed8", lw=2.0, label=r"Critical boundary $\rho = \kappa^{1/13}$ (sharp)")
    ax2.fill_between(kappas, 1.0, rho_adm_crit, color="#bfdbfe", alpha=0.38, label=r"Jointly stable region ($\rho^{13} < \kappa$)")
    ax2.fill_between(kappas, rho_adm_crit, rho_msf_crit, color="#fecaca", alpha=0.30, label="Admissibility diverges (MSF only)")

    # Plot certified configurations
    pts = [(4, 1.08, r"$(4, 1.08)$"), (16, 1.22, r"$(16, 1.22)$"), (32, 1.30, r"Opt $(32, 1.30)$"), (64, 1.35, r"$(64, 1.35)$")]
    for kp, rp, lbl in pts:
        col = "#b91c1c" if kp == 32 else "#1e3a8a"
        sz = 55 if kp == 32 else 30
        ax2.scatter([kp], [rp], color=col, s=sz, zorder=5)
        offset = (-18, -14) if kp == 32 else (3, -12)
        ax2.annotate(lbl, xy=(kp, rp), xytext=offset, textcoords="offset points",
                     fontsize=7.8, color=col, fontweight="bold" if kp == 32 else "normal")

    ax2.set_title(r"(b) Exact Geometric Stability Domain $1 < \rho < \kappa^{1/13}$")
    ax2.set_xlabel(r"Vertex contraction factor $\kappa$")
    ax2.set_ylabel(r"Geometric growth ratio $\rho$")
    ax2.set_xlim(2, 66)
    ax2.set_ylim(0.98, 2.25)
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.4)

    fig.tight_layout(pad=1.2)
    fig.savefig(FIG_DIR / "fig2_polylog_blowup_vs_geometric_horizon.png", dpi=300)
    plt.close(fig)


def make_fig3():
    c8 = json.loads((CERT_DIR / "cert08_zero_O_constants_and_boruvka_compression.json").read_text())
    c12 = json.loads((CERT_DIR / "cert12_cycle_support_filtering_exact.json").read_text())

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), dpi=300)

    labels = [
        "KPS $d^3$\n$\\gamma=128$",
        "KPS $d^3$\n$\\gamma=77$",
        "G$(4,1.08)$\n$\\varepsilon=1/8$",
        "G$(32,1.3)$\n$\\varepsilon=1/8$",
        "Opt $(32,1.3)$\n$\\varepsilon=7/16$",
    ]
    k_vals = [
        c8["kps_baselines"][0]["k_Bor_lb"],
        c8["kps_baselines"][1]["k_Bor_lb"],
        c8["geometric_configs"][0]["k_Bor"],
        c8["geometric_configs"][1]["k_Bor"],
        c8["geometric_configs"][3]["k_Bor"],
    ]
    log10_c = [
        math.log10(c8["kps_baselines"][0]["C_eps_lb_floor"]),
        math.log10(c8["kps_baselines"][1]["C_eps_lb_floor"]),
        math.log10(c8["geometric_configs"][0]["C_eps_ub_ceil"]),
        math.log10(c8["geometric_configs"][1]["C_eps_ub_ceil"]),
        math.log10(c8["geometric_configs"][3]["C_eps_ub_ceil"]),
    ]
    colors = ["#dc2626", "#f87171", "#60a5fa", "#2563eb", "#059669"]
    x = np.arange(len(labels))
    bars = ax1.bar(x, k_vals, color=colors, width=0.58, edgecolor="#1e293b", linewidth=0.7)
    for bar, kv, lc in zip(bars, k_vals, log10_c):
        ax1.text(bar.get_x() + bar.get_width() / 2.0, kv + 4.0,
                 f"$k={kv}$\n($10^{{{lc:.1f}}}$)", ha="center", va="bottom", fontsize=7.5)
    ax1.set_title(r"(a) Required Borůvka Phases $k_{\mathrm{Bor}}$ & $\log_{10} C_\varepsilon$")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=7.6)
    ax1.set_ylabel(r"Borůvka phases $k_{\mathrm{Bor}}$")
    ax1.set_ylim(0, 282)
    ax1.grid(True, axis="y", alpha=0.25, ls=":")
    ax1.annotate("$-106$ phases\n($>4.779\\times 10^{16}\\times$ lower $C_\\varepsilon$)",
                 xy=(4, 158), xytext=(2.15, 226),
                 arrowprops=dict(arrowstyle="->", color="#047857", lw=1.2),
                 fontsize=7.9, color="#065f46", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#ecfdf5", ec="#6ee7b7"))

    # (b) End-to-end exact cycle-support filtering on canonical graphs (cert12)
    gnames = [r["graph"].replace("_filter", "").replace("_", r"\_") for r in c12["graphs"]]
    gnames_clean = [r"$K_{12}$", r"$K_{16}$", r"$K_{20}$", r"$K_{8,8}$"]
    tot_m = [r["m"] for r in c12["graphs"]]
    kept = [r["filtered_size"] for r in c12["graphs"]]
    disc = [r["discarded_supported"] for r in c12["graphs"]]
    gx = np.arange(len(gnames_clean))
    b1 = ax2.bar(gx, kept, width=0.52, color="#1d4ed8", edgecolor="#1e293b", linewidth=0.7,
                 label=r"Retained $|F \cup U(F)|$ (MSF preserved)")
    b2 = ax2.bar(gx, disc, bottom=kept, width=0.52, color="#cbd5e1", edgecolor="#1e293b", linewidth=0.7,
                 label="Discarded $F$-supported edges")
    for idx, (m, k_e, d_e) in enumerate(zip(tot_m, kept, disc)):
        pct = 100.0 * d_e / m
        ax2.text(idx, m + 4, f"$-{pct:.0f}\\%$", ha="center", va="bottom", fontsize=8.0,
                 color="#0f172a", fontweight="bold")
    ax2.set_title("(b) Exact Cycle-Support Edge Filtering (Cert. 12)")
    ax2.set_xticks(gx)
    ax2.set_xticklabels(gnames_clean)
    ax2.set_ylabel("Edge count")
    ax2.set_ylim(0, max(tot_m) * 1.18)
    ax2.grid(True, axis="y", alpha=0.25, ls=":")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.8)

    fig.tight_layout(pad=1.2)
    fig.savefig(FIG_DIR / "fig3_boruvka_compression_and_graph_certificates.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED_3_FIGURES_PAPER130")
