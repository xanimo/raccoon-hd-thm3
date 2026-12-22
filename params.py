#!/usr/bin/env python3
# Table 2 at the parameters of p-11/lattice-hd-wallets thrc_core.py, the bounds of the two
# reductions, and a core-SVP estimate of the MSIS instance each ends at.
# The estimate is the usual one (BKZ-b reaches delta_b^d * q^(n/d), cost 0.292 b bits) and
# is not the lattice estimator. It says nothing about MLWE or Hint-MLWE.
from math import e, exp, log, log2, pi, sqrt
import sys


def tail_factor(d, sigma, bits=148):
    """c with Pr[|x|_2 > c sigma sqrt(d)] <= 2^-bits for d rounded gaussians of width sigma, by
    the chernoff bound of tail.py with proxy sigma^2 + 1/4: 2^-128 after 2^20 tweaks."""
    lo, hi = 1.0, 9.0
    for _ in range(80):
        m = (lo + hi) / 2
        if (d / 2) * (log(m) + 1 - m) > -bits * log(2):
            lo = m
        else:
            hi = m
    return sqrt(hi * (1 + 1 / (4 * sigma ** 2)))


def delta(b):
    return ((pi * b) ** (1 / b) * b / (2 * pi * e)) ** (1 / (2 * (b - 1)))


def msis_block(q, n, cols, beta):
    """Smallest BKZ block size that reaches norm beta in [A | I | t], or None if beta >= q."""
    if beta >= q:
        return None
    for b in range(50, 4000):
        ld = log(delta(b))
        d = min(cols, max(n + 1, round(sqrt(n * log(q) / ld))))
        if d * ld + n / d * log(q) <= log(beta):
            return b
    return 4000


def bounds(q, N, k, l, nu_t, nu_w, tau, sigma_t, sigma_w, n):
    Nk, Nkl = sqrt(N * k), sqrt(N * (k + l))
    mt, mw = q % 2**nu_t, q % 2**nu_w
    B2 = exp(.25) * (sqrt(n + 1) * tau * sigma_t + sigma_w) * Nkl + (tau * 2**nu_t + 2**(nu_w + 1)) * Nk
    se = tau * sigma_t * sqrt(n) * (tail_factor(N * l, sigma_t) * sqrt(N * l) + tail_factor(N * k, sigma_t) * sqrt(N * k))
    paper = B2 + sqrt(tau) + (tau * 2**nu_t + 2**(nu_w + 1)) * Nk
    via_base = B2 + se + (3 * tau * 2**nu_t + 2**(nu_w + 1)) * Nk + sqrt(tau) + (tau * 2**nu_t + 2**(nu_w + 1)) * Nk
    direct = B2 + se + (tau * (2**(nu_t - 1) + mt) + 2**(nu_w - 1) + 2 * mw) * Nk + sqrt(tau)
    return B2, se, {"table 2, no rerandomized key": paper, "forgery_transfers then table 2": via_base,
                    "raccoon_residual": direct}


def report(q, N, k, l, nu_t, nu_w, tau, sigma_t, sigma_w, n):
    B2, se, bs = bounds(q, N, k, l, nu_t, nu_w, tau, sigma_t, sigma_w, n)
    print("q %d (%.2f bits), q mod 2^nu_w %d, q mod 2^nu_t %d" % (q, log2(q), q % 2**nu_w, q % 2**nu_t))
    print("B2,z %.4e, tau(|s'|+|e'|) %.3e" % (B2, se))
    for name, bst in bs.items():
        bm = 2 * bst
        b = msis_block(q, N * k, N * (k + l + 1), bm)
        print("  %-32s B_ST-MSIS %.4e  B_MSIS %.4e  B_MSIS/q %.3f  %s"
              % (name, bst, bm, bm / q, "not hard: B_MSIS >= q" if b is None else "block %d, %.0f bits" % (b, 0.292 * b)))


REF = dict(q=562949953438721, N=256, k=9, l=9, nu_t=35, nu_w=38, tau=23, sigma_t=2**7, sigma_w=2**40, n=1000)

if __name__ == "__main__":
    report(**REF)
    if len(sys.argv) > 1 and sys.argv[1] == "search":
        print("\nraccoon_residual bound over nu_t and nu_w, other parameters as above:")
        print("nu_t nu_w  B_MSIS/q  block  bits")
        for nu_t in (31, 33, 35, 37, 39):
            for nu_w in (36, 38, 40, 42):
                p = dict(REF, nu_t=nu_t, nu_w=nu_w)
                _, _, bs = bounds(**p)
                bm = 2 * bs["raccoon_residual"]
                b = msis_block(p["q"], p["N"] * p["k"], p["N"] * (p["k"] + p["l"] + 1), bm)
                print("%4d %4d  %8.3f  %5s  %4s" % (nu_t, nu_w, bm / p["q"], b if b else "-",
                                                     "%.0f" % (0.292 * b) if b else "-"))
