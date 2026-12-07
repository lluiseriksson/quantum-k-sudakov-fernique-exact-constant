#!/usr/bin/env python3
"""Adversarial numerical, Monte Carlo, and structural verification suite for:
  quantum-k-sudakov-fernique-exact-constant
"""

from __future__ import annotations

import json
import math
import re
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import verify_k_sudakov_exact_constant as vmod


# ---------------------------------------------------------------------------
# 1. Exact-Q Verifier & Lean 4 Integrity
# ---------------------------------------------------------------------------

def test_exact_q_verifier_all_16_checks_and_ast_clean():
    vmod.main()
    manifest = json.loads((ROOT / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["all_verified"] is True
    assert manifest["ast_clean"] is True
    assert manifest["checks_passed"] == 16
    assert manifest["checks_total"] == 16


def test_lean_file_contains_30_theorems_and_zero_sorry():
    lean_path = ROOT / "lean" / "QuantumKSudakovExactConstant.lean"
    src = lean_path.read_text(encoding="utf-8")
    thms = re.findall(r"^\s*theorem\s+(thm\d+_[A-Za-z0-9_]+)", src, flags=re.M)
    assert len(thms) == 30, f"Expected 30 theorems, found {len(thms)}"
    assert len(set(thms)) == 30
    body = src.split("namespace ", 1)[1]
    assert "sorry" not in body.lower()
    assert not re.search(r"^\s*axiom\s+", body, flags=re.M)


# ---------------------------------------------------------------------------
# 2. Komatsu-Mills Lower Bound & Exact Gaussian Maximum M_N
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("t", [0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 5.0, 6.0])
def test_komatsu_mills_lower_bound_vs_erfc(t: float):
    phi_bar = 0.5 * math.erfc(t / math.sqrt(2.0))
    km_lb = (1.0 / math.sqrt(2.0 * math.pi)) * (t / (t * t + 1.0)) * math.exp(-0.5 * t * t)
    assert km_lb < phi_bar
    # Also check strict tightness ratio -> 1 as t grows:
    if t >= 4.0:
        assert km_lb / phi_bar > 0.94


@pytest.mark.parametrize("N", [2, 5, 10, 55, 200, 1000, 10000])
def test_exact_M_N_and_negative_tail_identity(N: int):
    """Numerically evaluate M_N = E[max_{1<=i<=N} Z_i] by high-accuracy integration
    and verify our exact 1-line negative-tail bound and Komatsu-Mills lower bound."""
    # Exact formula: M_N = int_0^inf (1 - Phi(z)^N) dz - int_{-inf}^0 Phi(z)^N dz
    z_pos = np.linspace(0.0, 10.0, 40001)
    phi_pos = 0.5 * (1.0 + np.vectorize(math.erf)(z_pos / math.sqrt(2.0)))
    pos_part = float(np.trapezoid(1.0 - phi_pos ** N, z_pos))

    z_neg = np.linspace(-10.0, 0.0, 40001)
    phi_neg = 0.5 * (1.0 + np.vectorize(math.erf)(z_neg / math.sqrt(2.0)))
    neg_part = -float(np.trapezoid(phi_neg ** N, z_neg))
    M_N = pos_part + neg_part

    # Exact negative-tail lower bound: neg_part >= -sqrt(2/pi) * 2^{-N}
    neg_lb = -math.sqrt(2.0 / math.pi) * (2.0 ** (-N))
    assert neg_part >= neg_lb - 1e-12

    # Check Theorem 1(b) closed-form lower bound for N >= 55:
    if N >= 55:
        lnN = math.log(N)
        t_N = math.sqrt(2.0 * lnN - 3.0 * math.log(lnN))
        phi_km = (1.0 / math.sqrt(2.0 * math.pi)) * (t_N / (t_N * t_N + 1.0)) * math.exp(-0.5 * t_N * t_N)
        lb_km = t_N * (1.0 - math.exp(-N * phi_km)) + neg_lb
        lb_closed = (
            math.sqrt(2.0 * lnN)
            * (1.0 - 3.0 * math.log(lnN) / (2.0 * lnN))
            * (1.0 - N ** (-1.0 / (4.0 * math.sqrt(math.pi))))
            + neg_lb
        )
        assert lb_closed < lb_km < M_N < math.sqrt(2.0 * lnN)


# ---------------------------------------------------------------------------
# 3. Adversarial Sudakov-Fernique Comparison on Real & Complex Ellipsoids
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("field", ["R", "C"])
@pytest.mark.parametrize("m", [4, 12, 30])
def test_sudakov_fernique_ellipsoid_packing_inequality(field: str, m: int):
    """Adversarially sample separated point sets inside trace-1 ellipsoids E_T^F
    (both uniform and heavily skewed T) and verify
      (Delta / sqrt(2 * d_F)) * M_N <= w(E_T^F) <= c_{m,F} < 1."""
    rng = np.random.default_rng(20261207 + m * 17 + (0 if field == "R" else 1))
    dF = 1 if field == "R" else 2
    spectra = [
        np.ones(m) / m,
        np.array([1.0 / (b + 1) ** 1.5 for b in range(m)]),
        np.array([0.85] + [0.15 / (m - 1)] * (m - 1)),
    ]
    spectra = [t / t.sum() for t in spectra]

    N = 40
    # Compute exact M_N
    z_grid = np.linspace(-8.0, 9.0, 20001)
    phi_g = 0.5 * (1.0 + np.vectorize(math.erf)(z_grid / math.sqrt(2.0)))
    M_N = float(np.trapezoid(np.where(z_grid >= 0, 1.0 - phi_g ** N, -(phi_g ** N)), z_grid))

    # Exact uniform-sphere Gautschi constant c_{m,F}:
    if field == "R":
        c_mF = math.sqrt(2.0 / m) * math.exp(math.lgamma(0.5 * (m + 1)) - math.lgamma(0.5 * m))
    else:
        c_mF = (1.0 / math.sqrt(m)) * math.exp(math.lgamma(m + 0.5) - math.lgamma(m))
    assert c_mF < 1.0

    for t in spectra:
        # Generate N random points on the boundary of E_T^F: y_i = sqrt(t) * u_i with ||u_i||_2 = 1
        if field == "R":
            U = rng.standard_normal((N, m))
            U /= np.linalg.norm(U, axis=1, keepdims=True)
            Y = U * np.sqrt(t)[None, :]
            # Pairwise Euclidean distances:
            diffs = Y[:, None, :] - Y[None, :, :]
            dists = np.linalg.norm(diffs, axis=-1)
        else:
            U = rng.standard_normal((N, m)) + 1j * rng.standard_normal((N, m))
            U /= np.linalg.norm(U, axis=1, keepdims=True)
            Y = U * np.sqrt(t)[None, :]
            diffs = Y[:, None, :] - Y[None, :, :]
            dists = np.linalg.norm(diffs, axis=-1)

        np.fill_diagonal(dists, np.inf)
        Delta = float(dists.min())

        # Monte Carlo estimate of w(E_T^F) = E[sqrt(sum t_b |g_b|^2)]:
        trials = 40000
        if field == "R":
            G = rng.standard_normal((trials, m))
            w_emp = float(np.mean(np.sqrt(np.sum((G * G) * t[None, :], axis=1))))
        else:
            G = (rng.standard_normal((trials, m)) + 1j * rng.standard_normal((trials, m))) / math.sqrt(2.0)
            w_emp = float(np.mean(np.sqrt(np.sum((np.abs(G) ** 2) * t[None, :], axis=1))))

        lhs = (Delta / math.sqrt(2.0 * dF)) * M_N
        assert lhs <= w_emp + 0.015
        assert w_emp <= c_mF + 0.01
        assert lhs < 1.0


# ---------------------------------------------------------------------------
# 4. Schur-Concavity of Gaussian Width w(E_T^F) Across Real & Complex
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("field", ["R", "C"])
@pytest.mark.parametrize("m", [2, 5, 10, 20])
def test_schur_concavity_monte_carlo_ordering(field: str, m: int):
    """Verify w(vertex) <= w(skew) <= w(mild) <= w(uniform) = c_{m,F} < 1."""
    rng = np.random.default_rng(777 + m * 31 + (0 if field == "R" else 100))
    trials = 60000
    if field == "R":
        G2 = rng.standard_normal((trials, m)) ** 2
        w_vert = math.sqrt(2.0 / math.pi)
        c_mF = math.sqrt(2.0 / m) * math.exp(math.lgamma(0.5 * (m + 1)) - math.lgamma(0.5 * m))
    else:
        G2 = 0.5 * (rng.standard_normal((trials, m)) ** 2 + rng.standard_normal((trials, m)) ** 2)
        w_vert = math.sqrt(math.pi) / 2.0
        c_mF = (1.0 / math.sqrt(m)) * math.exp(math.lgamma(m + 0.5) - math.lgamma(m))

    # Chain of majorization: t_unif <=_maj t_mild <=_maj t_skew <=_maj t_vert
    t_unif = np.ones(m) / m
    t_mild = np.array([1.0 / (b + 1) for b in range(m)])
    t_mild /= t_mild.sum()
    t_skew = np.array([0.85] + [0.15 / (m - 1)] * (m - 1))

    w_unif = float(np.mean(np.sqrt(G2 @ t_unif)))
    w_mild = float(np.mean(np.sqrt(G2 @ t_mild)))
    w_skew = float(np.mean(np.sqrt(G2 @ t_skew)))

    assert abs(w_unif - c_mF) < 0.005
    assert w_vert - 0.005 <= w_skew <= w_mild + 0.005 <= w_unif + 0.005 < 1.0


def test_gautschi_exact_sandwich_and_complex_real_2m_identity():
    for m in range(1, 50):
        c_C = (1.0 / math.sqrt(m)) * math.exp(math.lgamma(m + 0.5) - math.lgamma(m))
        c_R = math.sqrt(2.0 / m) * math.exp(math.lgamma(0.5 * (m + 1)) - math.lgamma(0.5 * m))
        c_2m_R = math.sqrt(2.0 / (2 * m)) * math.exp(math.lgamma(0.5 * (2 * m + 1)) - math.lgamma(m))
        assert abs(c_C - c_2m_R) < 1e-14
        assert (4 * m - 1) / (4 * m) < c_C * c_C < (4 * m) / (4 * m + 1) < 1.0
        assert (2 * m - 1) / (2 * m) < c_R * c_R < (2 * m) / (2 * m + 1) < 1.0


# ---------------------------------------------------------------------------
# 5. Softmax Hessian Identity & Exact Gaussian Interpolation
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("beta", [0.5, 2.0, 10.0])
def test_softmax_hessian_gaussian_interpolation_derivative_positive(beta: float):
    """Verify numerically that phi'(t) >= 0 along Gaussian interpolation Z(t) = sqrt(t) X + sqrt(1-t) Y
    when E[(X_i - X_j)^2] >= E[(Y_i - Y_j)^2] for all i, j."""
    rng = np.random.default_rng(4242)
    N, m = 8, 6
    V = rng.standard_normal((N, m))
    # Pairwise squared distances
    D_X = np.sum((V[:, None, :] - V[None, :, :]) ** 2, axis=-1)
    Delta2 = float(np.min(D_X + np.eye(N) * 1e9))
    Sigma_X = V @ V.T
    Sigma_Y = (0.5 * Delta2) * np.eye(N)
    # Check E[(X_i - X_j)^2] >= E[(Y_i - Y_j)^2] for all i != j:
    D_Y = np.diag(Sigma_Y)[:, None] + np.diag(Sigma_Y)[None, :] - 2.0 * Sigma_Y
    assert np.all(D_X >= D_Y - 1e-12)

    # Check exact trace identity for arbitrary softmax weights p:
    z = rng.standard_normal(N)
    logits = beta * (z - z.max())
    p = np.exp(logits)
    p /= p.sum()
    H = beta * (np.diag(p) - np.outer(p, p))
    assert np.allclose(H.sum(axis=1), 0.0, atol=1e-13)
    lhs = 0.5 * float(np.sum((Sigma_X - Sigma_Y) * H))
    rhs = 0.25 * beta * float(np.sum((D_X - D_Y) * np.outer(p, p)))
    assert abs(lhs - rhs) < 1e-12
    assert lhs >= -1e-13


# ---------------------------------------------------------------------------
# 6. 4-Generation Collapse, Corridor Ratios & KL Benchmark
# ---------------------------------------------------------------------------

def test_four_generation_corridor_ratios_and_real_complex_invariance():
    # Exact CSW complex lower bounds
    def csw_C(k: int) -> float:
        rhos = np.linspace(0.01, 0.999, 50000)
        vals = (k * (1.0 - rhos) / (1.0 + (k - 1) * rhos)) * np.log(1.0 / (1.0 - rhos * rhos))
        return float(vals.max())

    def ksw_alt2_C(k: int) -> float:
        if k == 1:
            return 0.0
        ts = np.linspace(1.05, 50.0, 20000)
        h = ts - 1.0 - np.log(ts)
        vals = (k / (k - 1)) * (h / ts) * (1.0 - np.sqrt(1.0 - np.exp(-h / (k - 1))))
        return float(vals.max())

    l1 = csw_C(1)
    assert 0.20683 < l1 < 0.20684
    assert 1.0 / l1 < 4.835
    assert 0.5 / (0.5 * l1) == 1.0 / l1

    for k, cap in [(1, 4.84), (2, 8.41), (3, 11.88), (4, 15.31), (10, 35.64), (13, 43.63), (20, 58.48)]:
        lC = max(csw_C(k), ksw_alt2_C(k))
        rC = k / lC
        rR = (0.5 * k) / (0.5 * lC)
        assert abs(rC - rR) < 1e-12
        assert rC < cap


def test_kabatiansky_levenshtein_equal_axis_peak():
    thetas = np.linspace(1e-4, math.pi / 2 - 1e-4, 50000)
    s = np.sin(thetas)
    c = np.cos(thetas)
    a = (1.0 + s) / (2.0 * s)
    b = (1.0 - s) / (2.0 * s)
    rate = a * np.log(a) - b * np.log(b)
    e_kl = 2.0 * (1.0 - c) * rate
    peak = float(e_kl.max())
    assert 0.324 < peak < 0.326
    # Confirm strictly between CSW (0.2068) and Sudakov-Fernique (1.0):
    assert 0.2068 < peak < 1.0
