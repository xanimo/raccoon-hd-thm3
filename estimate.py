#!/usr/bin/env python3
# Core-SVP estimates for MLWE (primal uSVP, the 2016 estimate) and MSIS (BKZ on [A | I | t]),
# and a search for Raccoon-G parameters at a given cap on signatures.
# Written from the formulas, not the lattice estimator. No dual or hybrid attack.
from math import ceil, comb, e, erf, exp, log, log2, pi, sqrt
import sys

_ld = {}


def ldelta(b):
    if b not in _ld:
        _ld[b] = log(((pi * b) ** (1 / b) * b / (2 * pi * e)) ** (1 / (2 * (b - 1))))
    return _ld[b]


def lwe_block(n, m, q, sigma):
    """Smallest block size b with sigma*sqrt(b) <= delta^(2b-d-1) * q^(m'/d), d = n+m'+1."""
    lq = log(q)

    def ok(b):
        ld = ldelta(b)
        lhs = log(sigma) + .5 * log(b)
        best = None
        # the best number of samples is near sqrt(n lq / ld) - n
        for mm in {m, max(1, min(m, round(sqrt(n * lq / ld)) - n)), max(1, m // 2), max(1, 3 * m // 4)}:
            d = n + mm + 1
            if (2 * b - d - 1) * ld + mm / d * lq >= lhs:
                return True
        return False
    lo, hi = 50, 6000
    if ok(lo):
        return lo
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def sis_block(n, cols, q, beta):
    """Smallest block size that reaches l2 norm beta, None if beta >= q."""
    if beta >= q:
        return None
    lq, lb = log(q), log(beta)

    def ok(b):
        ld = ldelta(b)
        d = min(cols, max(n + 1, round(sqrt(n * lq / ld))))
        return d * ld + n / d * lq <= lb
    lo, hi = 50, 6000
    if ok(lo):
        return lo
    if not ok(hi):
        return hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def entropy_rounded_normal(s):
    """Bits of a normal of deviation s rounded to an integer."""
    if s > 8:
        return log2(s * sqrt(2 * pi * e))
    h, x = 0.0, 0
    cdf = lambda v: .5 * (1 + erf(v / (s * sqrt(2))))
    while True:
        p = cdf(x + .5) - cdf(x - .5)
        if p < 1e-15:
            break
        h -= (1 if x == 0 else 2) * p * log2(p)
        x += 1
    return h


def min_tau(N, lam=128):
    t = 1
    while log2(comb(N, t)) + t < lam:
        t += 1
    return t


def tail_factor(d, sigma, bits=148):
    """c with Pr[|x|_2 > c sigma sqrt(d)] <= 2^-bits for d rounded gaussians of width sigma, by
    the bound of Tail.lean with proxy (sigma + 1/2)^2: 2^-128 after 2^20 tweaks."""
    lo, hi = 1.0, 9.0
    for _ in range(80):
        m = (lo + hi) / 2
        if (d / 2) * (log(m) + 1 - m) > -bits * log(2):
            lo = m
        else:
            hi = m
    return sqrt(hi) * (1 + 1 / (2 * sigma))


def derive(N, k, l, qbits, nu_t, nu_w, Q, n, lam=128, q=None, sigma_t=None, sigma_w=None, tau=None, tight=None,
           seed=16):
    """Everything table 2 fixes from the free parameters, and the sizes."""
    q = q or 2 ** qbits
    tau = tau or min_tau(N, lam)
    lgN = log2(N)
    BH = Q * tau * (1 + N * (lam + 1 + 2 * lgN) / sqrt(Q))
    sigma_t = sigma_t or 2 * sqrt(l + k) * lgN
    sigma_w = sigma_w or 2 * sqrt(BH * (l + k)) * lgN
    sigma = 1 / sqrt(2 * (1 / sigma_t ** 2 + BH / sigma_w ** 2))
    Nk, Nkl = sqrt(N * k), sqrt(N * (k + l))
    mt, mw = q % 2 ** nu_t, q % 2 ** nu_w
    B2 = exp(.25) * (sqrt(n + 1) * tau * sigma_t + sigma_w) * Nkl + (tau * 2 ** nu_t + 2 ** (nu_w + 1)) * Nk
    sz = sqrt(sigma_w ** 2 + tau * sigma_t ** 2 * (n + 1))
    sh = sqrt(sz ** 2 + tau * 2 ** (2 * nu_t) / 12) / 2 ** nu_w
    sh = sqrt(sh ** 2 + 1 / 6)
    if tight:
        # the verifier's bound as a multiple of the root mean square norm of an honest
        # signature at depth n, in place of table 2's worst case
        B2 = tight * sqrt(N * l * sz ** 2 + 4 ** nu_w * N * k * sh ** 2)
    se = tau * sigma_t * sqrt(n) * (tail_factor(N * l, sigma_t) * sqrt(N * l) + tail_factor(N * k, sigma_t) * sqrt(N * k))
    BST = B2 + se + (tau * (2 ** (nu_t - 1) + mt) + 2 ** (nu_w - 1) + 2 * mw) * Nk + sqrt(tau)
    BM = 2 * BST
    key = ceil(N * k * max(1, log2(q) - nu_t) / 8) + seed + 32
    sig = 32 + ceil(N * l * (entropy_rounded_normal(sz) + .25) / 8) + ceil(N * k * (entropy_rounded_normal(sh) + .25) / 8)
    return dict(q=q, tau=tau, sigma_t=sigma_t, sigma_w=sigma_w, sigma=sigma, B2=B2, BM=BM, key=key, sig=sig,
                spend=key + sig, N=N, k=k, l=l, nu_t=nu_t, nu_w=nu_w, Q=Q, n=n)


def security(p):
    b_key = lwe_block(p["N"] * p["l"], p["N"] * p["k"], p["q"], p["sigma_t"])
    b_hint = lwe_block(p["N"] * p["l"], p["N"] * p["k"], p["q"], p["sigma"])
    b_sis = sis_block(p["N"] * p["k"], p["N"] * (p["k"] + p["l"] + 1), p["q"], p["BM"])
    return b_key, b_hint, b_sis


def show(name, p):
    bk, bh, bs = security(p)
    f = lambda b: "not hard" if b is None else "%d (%.0f bits)" % (b, .292 * b)
    print("%s: N %d k %d l %d q 2^%.1f tau %d nu_t %d nu_w %d Q 2^%.0f n %d" % (
        name, p["N"], p["k"], p["l"], log2(p["q"]), p["tau"], p["nu_t"], p["nu_w"], log2(p["Q"]), p["n"]))
    print("  sigma_t 2^%.1f sigma_w 2^%.1f sigma 2^%.1f  B2,z 2^%.1f  B_MSIS/q %.3f" % (
        log2(p["sigma_t"]), log2(p["sigma_w"]), log2(p["sigma"]), log2(p["B2"]), p["BM"] / p["q"]))
    print("  mlwe key %s, mlwe with hints %s, msis %s" % (f(bk), f(bh), f(bs)))
    print("  on chain: key %d + signature %d = %d bytes" % (p["key"], p["sig"], p["spend"]))


# Blocks the lattice estimator's bdd attack takes off the usvp estimate at these sizes: it gave
# 9 to 11 on the three sets in upstream/out.txt.
BDD = 10


def search(Q, n, target, lam=128, tight=None):
    best = []
    for N in (256, 512):
        for k in range(2, 10):
            for l in range(max(2, k - 2), k + 3):
                for qbits in range(22, 52):
                    # one representative q per size: 2^qbits + 1 has remainder 1 at every nu
                    q = 2 ** qbits + 1
                    base = derive(N, k, l, qbits, 4, 4, Q, n, lam, q=q)
                    if (lwe_block(N * l, N * k, q, base["sigma"]) - BDD) * .292 < target:
                        continue
                    for nu_w in range(4, qbits - 2):
                        for nu_t in range(1, qbits - 2):
                            p = derive(N, k, l, qbits, nu_t, nu_w, Q, n, lam, q=q, tight=tight)
                            if p["BM"] >= q:
                                break
                            bs = sis_block(N * k, N * (k + l + 1), q, p["BM"])
                            if bs is None or bs * .292 < target:
                                break
                            best.append((p["spend"], p))
    best.sort(key=lambda x: x[0])
    return [p for _, p in best]


if __name__ == "__main__":
    # ML-DSA-44's MLWE, for calibration: the specification gives block 423, 123 bits
    print("ml-dsa-44 mlwe block %d" % lwe_block(1024, 1024, 8380417, sqrt(2)))
    ref = derive(256, 9, 9, 49, 35, 38, 2 ** 60, 1000, q=562949953438721, sigma_t=2 ** 7, sigma_w=2 ** 40, tau=23)
    show("reference", ref)
    if len(sys.argv) > 1:
        lq, n = int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 1000
        bk, bh, bs = security(ref)
        target = float(sys.argv[3]) if len(sys.argv) > 3 else .292 * min(bk, bh, bs)
        print("\ncap 2^%d signatures, depth %d, at least %.0f bits on all three:" % (lq, n, target))
        tight = float(sys.argv[4]) if len(sys.argv) > 4 else None
        res = search(2 ** lq, n, target, tight=tight)
        seen = set()
        for p in res:
            key = (p["N"], p["k"], p["l"])
            if key in seen:
                continue
            seen.add(key)
            show("  candidate", p)
            if len(seen) == 4:
                break
