#!/usr/bin/env python3
"""Generate 3 publication-grade 300-DPI figures for:
  quantum-k-sudakov-fernique-exact-constant
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "figure.dpi": 300,
})

KAPPA_STAR = 5.2882267


def csw_C(k: int) -> float:
    rhos = np.linspace(0.01, 0.999, 40000)
    vals = (k * (1.0 - rhos) / (1.0 + (k - 1) * rhos)) * np.log(1.0 / (1.0 - rhos * rhos))
    return float(vals.max())


def ksw_alt2_C(k: int) -> float:
    if k == 1:
        return 0.0
    ts = np.linspace(1.05, 60.0, 20000)
    h = ts - 1.0 - np.log(ts)
    vals = (k / (k - 1)) * (h / ts) * (1.0 - np.sqrt(1.0 - np.exp(-h / (k - 1))))
    return float(vals.max())


def L_C(k: int) -> float:
    return max(csw_C(k), ksw_alt2_C(k))


def make_fig1() -> None:
    ks = np.arange(1, 21)
    gen1 = np.array([KAPPA_STAR * (4 ** k) * (k ** 3) for k in ks], dtype=float)
    gen2 = np.array([
        KAPPA_STAR * max(((2 * k - 2 * r + 1) ** 2) * (r ** 3) for r in range(1, k + 1))
        for k in ks
    ], dtype=float)
    gen3 = KAPPA_STAR * ks
    gen4 = ks.astype(float)

    l_vals = np.array([L_C(int(k)) for k in ks])
    ratio_gen3 = gen3 / l_vals
    ratio_gen4 = gen4 / l_vals

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # Panel (a): 4-generation upper constant collapse
    ax1.semilogy(ks, gen1, "s--", color="#9aa5b1", lw=1.6, ms=4.2, label=r"Gen 1 [7]: $\kappa_*\,4^k k^3$")
    ax1.semilogy(ks, gen2, "^-.", color="#d97706", lw=1.7, ms=4.5, label=r"Gen 2 [8]: $\kappa_*\,B_{\mathrm{poly}}(k)^2$")
    ax1.semilogy(ks, gen3, "o-", color="#2563eb", lw=2.0, ms=4.6, label=r"Gen 3 [9]: $\kappa_*\,k$ (Minkowski)")
    ax1.semilogy(ks, gen4, "D-", color="#059669", lw=2.3, ms=5.0, label=r"This work (Gen 4): $k$ (Sudakov–Fernique)")

    ax1.annotate(
        r"$5.29\times$ collapse" + "\n" + r"for ALL $k \geq 1$",
        xy=(14, 14.0), xytext=(11.2, 2.5e2),
        arrowprops=dict(arrowstyle="->", color="#059669", lw=1.3),
        fontsize=8.3, color="#065f46", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.25", fc="#ecfdf5", ec="#059669", alpha=0.95),
    )
    ax1.annotate(
        r"$5.55\times 10^8\times$ vs. Gen 1" + "\n" + r"at $k=10$",
        xy=(10, 10.0), xytext=(1.4, 8.0e8),
        arrowprops=dict(arrowstyle="->", color="#475569", lw=1.1, ls=":"),
        fontsize=8.0, color="#334155",
        bbox=dict(boxstyle="round,pad=0.25", fc="#f8fafc", ec="#94a3b8", alpha=0.95),
    )

    ax1.set_title(r"(a) Four-Generation Collapse of Complex Ceiling $U^{\mathbb{C}}(k)$")
    ax1.set_xlabel(r"Antidistinguishability order $k$")
    ax1.set_ylabel(r"Upper constant $U^{\mathbb{C}}(k)$ (log scale)")
    ax1.set_xlim(0.5, 20.5)
    ax1.set_ylim(0.5, 2e17)
    ax1.set_xticks([1, 4, 8, 12, 16, 20])
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94)

    # Panel (b): Total subcritical corridor ratio U^F(k) / L^F(k)
    ax2.plot(ks, ratio_gen3, "o--", color="#2563eb", lw=1.9, ms=4.5, label=r"Gen 3 [9] ($\kappa_* k / L^{\mathbb{C}}$)")
    ax2.plot(ks, ratio_gen4, "D-", color="#059669", lw=2.3, ms=5.0, label=r"This work (Gen 4: $k / L^{\mathbb{C}}$)")
    ax2.fill_between(ks, ratio_gen4, ratio_gen3, color="#10b981", alpha=0.12, label=r"Eliminated Minkowski slack ($5.29\times$)")
    ax2.axhline(5.0, color="#dc2626", ls=":", lw=1.2, alpha=0.8)

    ax2.annotate(
        r"$k=1$: $25.6 \to \mathbf{4.83}$" + "\n" + r"(sub-$5\times$ pinning!)",
        xy=(1, ratio_gen4[0]), xytext=(3.8, 56),
        arrowprops=dict(arrowstyle="->", color="#059669", lw=1.3),
        fontsize=8.3, color="#065f46", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.25", fc="#ecfdf5", ec="#059669", alpha=0.95),
    )
    ax2.annotate(
        r"$k=20$: $309.1 \to \mathbf{58.5}$",
        xy=(20, ratio_gen4[-1]), xytext=(11.8, 125),
        arrowprops=dict(arrowstyle="->", color="#059669", lw=1.3),
        fontsize=8.3, color="#065f46",
        bbox=dict(boxstyle="round,pad=0.25", fc="#ecfdf5", ec="#059669", alpha=0.95),
    )

    ax2.set_title(r"(b) Total Subcritical Corridor Ratio $U^{\mathbb{F}}(k)/L^{\mathbb{F}}(k)$ ($\mathbb{C}$ and $\mathbb{R}$)")
    ax2.set_xlabel(r"Antidistinguishability order $k$")
    ax2.set_ylabel(r"Corridor width factor $U^{\mathbb{F}}(k)/L^{\mathbb{F}}(k)$")
    ax2.set_xlim(0.5, 20.5)
    ax2.set_ylim(0, 340)
    ax2.set_xticks([1, 4, 8, 12, 16, 20])
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_four_generation_collapse_and_corridor.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    ms = np.arange(1, 31)
    c_C = np.array([(1.0 / math.sqrt(m)) * math.exp(math.lgamma(m + 0.5) - math.lgamma(m)) for m in ms])
    c_R = np.array([math.sqrt(2.0 / m) * math.exp(math.lgamma(0.5 * (m + 1)) - math.lgamma(0.5 * m)) for m in ms])

    # Intermediate skewed spectra t_b proportional to b^{-1.5} via deterministic Monte Carlo
    rng = np.random.default_rng(20261207)
    w_skew_C = []
    w_skew_R = []
    trials = 25000
    G2_R = rng.standard_normal((trials, 30)) ** 2
    G2_C = 0.5 * (rng.standard_normal((trials, 30)) ** 2 + rng.standard_normal((trials, 30)) ** 2)
    for m in ms:
        t = np.array([1.0 / ((b + 1) ** 1.5) for b in range(m)])
        t /= t.sum()
        w_skew_R.append(float(np.mean(np.sqrt(G2_R[:, :m] @ t))))
        w_skew_C.append(float(np.mean(np.sqrt(G2_C[:, :m] @ t))))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # Panel (a): Schur-concave Gaussian-width envelopes
    ax1.axhline(1.0, color="#111827", ls="-", lw=1.3, label=r"Universal Jensen ceiling $w(\mathcal{E}_T^{\mathbb{F}}) < 1$")
    ax1.plot(ms, c_C, "o-", color="#2563eb", lw=2.0, ms=3.5, label=r"Uniform sphere $c_{m,\mathbb{C}}$ (Schur max in $\mathbb{C}$)")
    ax1.plot(ms, w_skew_C, "--", color="#60a5fa", lw=1.6, label=r"Power-law $t_b \propto b^{-3/2}$ ($\mathbb{C}$)")
    ax1.plot(ms, c_R, "s-", color="#059669", lw=2.0, ms=3.5, label=r"Uniform sphere $c_{m,\mathbb{R}}$ (Schur max in $\mathbb{R}$)")
    ax1.plot(ms, w_skew_R, "--", color="#34d399", lw=1.6, label=r"Power-law $t_b \propto b^{-3/2}$ ($\mathbb{R}$)")
    ax1.axhline(math.sqrt(math.pi) / 2.0, color="#1d4ed8", ls=":", lw=1.2, label=r"Complex vertex floor $\sqrt{\pi}/2 \approx 0.8862$")
    ax1.axhline(math.sqrt(2.0 / math.pi), color="#047857", ls=":", lw=1.2, label=r"Real vertex floor $\sqrt{2/\pi} \approx 0.7979$")

    ax1.set_title(r"(a) Schur-Concave Gautschi Gaussian-Width Envelopes")
    ax1.set_xlabel(r"Ellipsoid dimension $m$")
    ax1.set_ylabel(r"Normalized Gaussian width $w(\mathcal{E}_T^{\mathbb{F}})$")
    ax1.set_xlim(0.5, 30.5)
    ax1.set_ylim(0.77, 1.02)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.6)

    # Panel (b): Non-asymptotic M_N / sqrt(2 ln N) vs Theorem 1(b) closed-form lower bound
    exps = np.linspace(2.0, 30.0, 200)
    lnN = exps * math.log(10.0)
    t_N = np.sqrt(2.0 * lnN - 3.0 * np.log(lnN))
    # Exact Komatsu-Mills lower bound divided by sqrt(2 ln N):
    phi_km = (1.0 / math.sqrt(2.0 * math.pi)) * (t_N / (t_N * t_N + 1.0)) * np.exp(-0.5 * t_N * t_N)
    # Note N * phi_km = exp(lnN) * phi_km = (1/sqrt(2*pi)) * (t_N/(t_N^2+1)) * (lnN)^{1.5}
    N_phi_km = (1.0 / math.sqrt(2.0 * math.pi)) * (t_N / (t_N * t_N + 1.0)) * (lnN ** 1.5)
    lb_km_ratio = (t_N / np.sqrt(2.0 * lnN)) * (1.0 - np.exp(-N_phi_km))
    lb_closed_ratio = (1.0 - 3.0 * np.log(lnN) / (2.0 * lnN)) * (1.0 - np.exp(-lnN / (4.0 * math.sqrt(math.pi))))

    # Asymptotic exact M_N / sqrt(2 ln N) via Extreme Value Theory: 1 - (ln(4*pi*ln N) - 2*gamma_E) / (4*ln N)
    gamma_E = 0.5772156649
    exact_asymp_ratio = 1.0 - (np.log(4.0 * math.pi * lnN) - 2.0 * gamma_E) / (4.0 * lnN)

    # Exact quadrature check points for N = 10^2, 10^3, 10^4, 10^5, 10^6:
    quad_exps = [2, 3, 4, 5, 6]
    quad_ratios = []
    z_g = np.linspace(-6.0, 9.5, 30001)
    phi_g = 0.5 * (1.0 + np.vectorize(math.erf)(z_g / math.sqrt(2.0)))
    for e in quad_exps:
        N = 10 ** e
        M_N = float(np.trapezoid(np.where(z_g >= 0, 1.0 - phi_g ** N, -(phi_g ** N)), z_g))
        quad_ratios.append(M_N / math.sqrt(2.0 * math.log(N)))

    ax2.axhline(1.0, color="#111827", ls="-", lw=1.2, label=r"Asymptotic limit $1$")
    ax2.plot(exps, exact_asymp_ratio, "-", color="#2563eb", lw=2.0, label=r"Asymptotic EVT expansion of $M_N / \sqrt{2\ln N}$")
    ax2.plot(quad_exps, quad_ratios, "o", color="#1d4ed8", ms=5.5, zorder=5, label=r"Direct quadrature ($N = 10^2 \dots 10^6$)")
    ax2.plot(exps, lb_km_ratio, "--", color="#059669", lw=1.9, label=r"Gordon–Mills bound (Thm 1b, eq. (5))")
    ax2.plot(exps, lb_closed_ratio, "-.", color="#d97706", lw=1.8, label=r"Explicit closed form (Thm 1b, eq. (6))")

    ax2.set_title(r"(b) Self-Contained Non-Asymptotic $M_N / \sqrt{2\ln N}$ Convergence")
    ax2.set_xlabel(r"Bucket scale $\log_{10} N$")
    ax2.set_ylabel(r"Normalized Gaussian maximum $M_N / \sqrt{2\ln N}$")
    ax2.set_xlim(1.5, 30.5)
    ax2.set_ylim(0.18, 1.04)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.8)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_sudakov_fernique_gaussian_width_and_MN.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # Panel (a): Trace-1 real ellipsoid metric entropy landscape vs cos(theta)
    u = np.linspace(0.02, 0.995, 2000)
    s = np.sqrt(1.0 - u * u)
    e_csw = (1.0 - u) * np.log(1.0 / (1.0 - u * u))
    a = (1.0 + s) / (2.0 * s)
    b = (1.0 - s) / (2.0 * s)
    e_kl = 2.0 * (1.0 - u) * (a * np.log(a) - b * np.log(b))

    ax1.axhline(1.0, color="#059669", lw=2.3, ls="-", label=r"This work (all $\mathcal{E}_T^{\mathbb{R}}$): $E_{\mathrm{ell}}^{\mathbb{R}} \leq 1.0$")
    ax1.plot(u, e_kl, "--", color="#7c3aed", lw=2.0, label=r"Kabatiansky–Levenshtein (sphere only, peak $0.325$)")
    ax1.plot(u, e_csw, "-", color="#2563eb", lw=2.1, label=r"CSW spherical packing (lower bound, peak $0.2068$)")
    ax1.fill_between(u, e_csw.max(), 1.0, color="#10b981", alpha=0.10, label=r"Certified universal pin $E_{\mathrm{ell}}^{\mathbb{R}} \in [0.2068, 1.0]$")

    idx_csw = int(np.argmax(e_csw))
    idx_kl = int(np.argmax(e_kl))
    ax1.plot(u[idx_csw], e_csw[idx_csw], "o", color="#1d4ed8", ms=6)
    ax1.plot(u[idx_kl], e_kl[idx_kl], "s", color="#6d28d9", ms=6)

    ax1.annotate(
        r"Prior Minkowski ceiling [9]: $5.288$" + "\n" + r"(off-chart, $5.29\times$ higher!)",
        xy=(0.72, 1.0), xytext=(0.42, 0.78),
        arrowprops=dict(arrowstyle="->", color="#64748b", lw=1.2),
        fontsize=8.0, color="#334155",
        bbox=dict(boxstyle="round,pad=0.25", fc="#f8fafc", ec="#94a3b8", alpha=0.95),
    )

    ax1.set_title(r"(a) Trace-$1$ Real Ellipsoid Metric Entropy Pinning $E_{\mathrm{ell}}^{\mathbb{R}}$")
    ax1.set_xlabel(r"Spherical-code correlation parameter $u = \cos\theta$")
    ax1.set_ylabel(r"Entropy rate $\Delta^2 \ln M(\mathcal{E}_T^{\mathbb{R}}, \Delta)$")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 1.15)
    ax1.legend(loc="center left", bbox_to_anchor=(0.02, 0.52), frameon=True, framealpha=0.95, fontsize=7.6)

    # Panel (b): Complete Gen-4 two-sided complex vs real subcritical corridors
    ks = np.arange(1, 11)
    lC = np.array([L_C(int(k)) for k in ks])
    uC = ks.astype(float)
    lR = 0.5 * lC
    uR = 0.5 * uC

    ax2.plot(ks, uC, "D-", color="#2563eb", lw=2.1, ms=4.8, label=r"Complex upper $U_{\mathrm{SF}}^{\mathbb{C}}(k) = k$")
    ax2.plot(ks, lC, "o--", color="#1d4ed8", lw=1.7, ms=4.2, label=r"Complex lower $L^{\mathbb{C}}(k)$")
    ax2.fill_between(ks, lC, uC, color="#3b82f6", alpha=0.14)

    ax2.plot(ks, uR, "s-", color="#059669", lw=2.1, ms=4.8, label=r"Real upper $U_{\mathrm{SF}}^{\mathbb{R}}(k) = k/2$")
    ax2.plot(ks, lR, "^--", color="#047857", lw=1.7, ms=4.2, label=r"Real lower $L^{\mathbb{R}}(k) = \frac{1}{2}L^{\mathbb{C}}(k)$")
    ax2.fill_between(ks, lR, uR, color="#10b981", alpha=0.18)

    ax2.annotate(
        r"$k=1$ ($\mathbb{C}$): $[0.207, \mathbf{1.0}]$" + "\n" + r"$k=1$ ($\mathbb{R}$): $[0.103, \mathbf{0.5}]$",
        xy=(1.0, 1.0), xytext=(2.6, 5.8),
        arrowprops=dict(arrowstyle="->", color="#0f172a", lw=1.2),
        fontsize=8.2, color="#0f172a", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.28", fc="#fefce8", ec="#ca8a04", alpha=0.95),
    )

    ax2.set_title(r"(b) Gen-4 Subcritical Corridors ($\mathbb{C}$ vs. $\mathbb{R}$, Exact Factor $2$)")
    ax2.set_xlabel(r"Antidistinguishability order $k$")
    ax2.set_ylabel(r"Asymptotic rate $(\ln n)(1 - c_{\mathrm{opt}}^{\mathbb{F}}(n,k))$")
    ax2.set_xlim(0.6, 10.4)
    ax2.set_ylim(0.0, 10.8)
    ax2.set_xticks(ks)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.8)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_trace1_ellipsoid_entropy_and_dual_corridor.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    make_fig1()
    make_fig2()
    make_fig3()
    print("FIGURES_GENERATED=3")


if __name__ == "__main__":
    main()
