#!/usr/bin/env python3
# Pretzel's secant sum (eprint 2026/2970, section 2.3 and theorem 5.2) at our parameters.
#
# Their measurement-hiding theorem pays kappa = 2^max Lambda, and the sharpened form of
# their section 5.5 pays sqrt(kappa), for
#
#     Lambda(xi) = sum over coefficients of 2 t_i log2 sec(2 pi xi_i / q),
#
# t_i the CBD parameter of the auxiliary error. Their verifier checks this sum, since an
# l2 bound alone does not cap it, log2 sec blowing up at q/4.
#
# Over the l2 ball of radius B intersected with an l_inf cap Z, log2 sec being convex,
# the worst case sits at B^2 / Z^2 coefficients at the cap. In the small angle regime the
# cap cancels, leaving
#
#     Lambda_max = 4 pi^2 t r^2 / ln 2,   r = B / q,
#
# which `closed` checks against the exact count. Linear in t where the fourier route of
# 2026/3637 is exponential in the auxiliary width, which is the whole difference.
#
# The radius is the rewritten response at the base key, BM/2, and not the verifier's B2:
# a forgery under a derived key is rewritten to the base key before extraction, since the
# chain binds the child's key into the hash input rather than targeting the child.
import os
import random
import sys
from math import comb, cos, log, log2, pi, sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from estimate import lwe_block, tail_factor  # noqa: E402
import toy  # noqa: E402


def lsec(x, q):
    a = 2 * pi * x / q
    return float("inf") if abs(a) >= pi / 2 - 1e-12 else -log2(abs(cos(a)))


def closed(t, r):
    return 4 * pi ** 2 * t * r * r / log(2)


def exact(t, B, Z, q):
    return int(B * B / (Z * Z)) * 2 * t * lsec(Z, q)


def honest(S, p, q, runs, t):
    """Lambda on signatures the signer actually produces, at the verifier's radius."""
    vals, seen = [], 0
    for i in range(runs):
        mu = b"m%d" % i
        ch, z, h = S.sign(S_KEY[0], S_KEY[1], mu)
        assert S.verify(S_KEY[0], mu, (ch, z, h))
        cs = [x for zi in S.centre(z, q) for x in zi]
        cs += [x << p["nu_w"] for hi in h for x in hi]
        vals.append(sum(2 * t * lsec(x, q) for x in cs))
        seen = max(seen, max(abs(x) for x in cs))
    return vals, seen


def main(runs):
    global S_KEY
    rng = random.Random(1)
    p, q, _ = toy.pick()
    S = toy.Scheme(p, q, rng)
    S_KEY = S.keygen()
    B2, BST = float(p["B2"]), float(p["BM"]) / 2
    t = int(os.environ.get("RG_TAUX", "8"))
    name = os.environ.get("RG_SET", "default")
    print("%s: q = %d, verifier B2/q = %.4f, rewritten BM/2/q = %.4f"
          % (name, q, B2 / q, BST / q))
    print("\nthe closed form against the exact worst case, t = %d" % t)
    for label, B in (("verifier B2", B2), ("rewritten BM/2", BST)):
        print("  %-15s r = %.4f  closed %.1f  exact at 2^24 %.1f  at 2^23 %.1f"
              % (label, B / q, closed(t, B / q), exact(t, B, 2 ** 24, q),
                 exact(t, B, 2 ** 23, q)))
    vals, seen = honest(S, p, q, runs, t)
    print("\nhonest signatures, %d of them, at the verifier's radius" % runs)
    print("  Lambda min %.2f mean %.2f max %.2f, largest coefficient %.4f of q/4"
          % (min(vals), sum(vals) / len(vals), max(vals), seen / (q / 4)))
    print("\nthe auxiliary noise against the loss, at the rewritten radius")
    print("  %-4s %-10s %-9s %-10s %s" % ("t", "aux bits", "Lambda", "sqrt(kappa)", "net"))
    for tt in (1, 2, 3, 4, 6, 8, 12, 16):
        bits = 0.292 * lwe_block(1280, 1280, q, (tt / 2) ** .5)
        L = closed(tt, BST / q)
        print("  %-4d %-10.1f %-9.1f 2^%-8.1f %.1f" % (tt, bits, L, L / 2, bits - L / 2))


def cap(p, q):
    """An l_inf bound on the response rewritten to the base key, from the encoder's caps on
    z and h, the rounding, and the tweaks summed to depth n. A coefficient of c v is a
    signed sum of tau coefficients of v, so it is at most sqrt(tau) |v|_2."""
    S = toy.Scheme
    tau, l, k, nt, nw, n = p["tau"], p["l"], p["k"], p["nu_t"], p["nu_w"], p["n"]
    st = p["sigma_t"]
    mt, mw = q % 2 ** nt, q % 2 ** nw
    zc = ((S.ZMAX + 1) << S.ZK) - 1
    hc = ((S.HMAX + 1) << S.HK) - 1
    s2 = st * sqrt(n) * tail_factor(256 * l, st) * sqrt(256 * l)
    e2 = st * sqrt(n) * tail_factor(256 * k, st) * sqrt(256 * k)
    zz = zc + sqrt(tau) * s2
    zu = (hc + .5) * 2 ** nw + 2 * mw + tau * (2 ** (nt - 1) + mt) + sqrt(tau) * e2
    return max(zz, zu)


def hybrid():
    """The constants of notes/hybrid.md. log sec(a) / a^2 increases on (0, pi/2), so under
    the cap Z each term is at most x^2 log2 sec(2 pi Z / q) / Z^2, and Lambda is at most
    2 t B^2 log2 sec(2 pi Z / q) / Z^2 with no convexity argument."""
    p, q, _ = toy.pick()
    B = float(p["BM"]) / 2
    Z = cap(p, q)
    g = lsec(Z, q) / Z ** 2
    nc = comb(256, p["tau"]) * 2 ** p["tau"]
    print("\nnotes/hybrid.md: cap Z = %.3e, %.3f of q/4, bound over closed form %.4f"
          % (Z, Z / (q / 4), 2 * g * B * B / closed(1, B / q)))
    print("  log2 |C| = %.1f, b_N = (log4 N + 2) / N = 2^%.1f"
          % (log2(nc), log2((log2(nc) / 2 + 2) / nc)))
    print("  %-4s %-10s %-9s %s" % ("t", "aux bits", "Lambda", "aux less Lambda"))
    for t in (1, 2, 3, 4, 8):
        bits = 0.292 * lwe_block(1280, 1280, q, (t / 2) ** .5)
        L = 2 * t * g * B * B
        print("  %-4d %-10.1f %-9.2f %.1f" % (t, bits, L, bits - L))


def capcheck():
    """Honest signatures under keys at several depths, rewritten to the base key: the
    largest coefficient against the cap and the l2 norm against BM/2. A check of the
    rewriting and of the bound's direction, not a proof of it."""
    p, q, _ = toy.pick()
    S = toy.Scheme(p, q, random.Random(7))
    nw, Z, B = p["nu_w"], cap(p, q), float(p["BM"]) / 2
    t0, s0 = S.keygen()
    wi = w2 = 0.0
    for depth in (0, 1, 8, 31):
        t, s = t0, s0
        for _ in range(depth):
            t, s, _, _ = S.rand(t, s)
        sacc = [[a - b for a, b in zip(x, y)] for x, y in zip(s, s0)]
        for i in range(4):
            mu = b"d%d-%d" % (depth, i)
            ch, z, h = S.sign(t, s, mu)
            assert S.verify(t, mu, (ch, z, h))
            c = S.chal(ch)
            w = S.commit(t, (ch, z, h))
            cs = S.centre(S.mulc(c, sacc), q)
            zr = [[a - b for a, b in zip(x, y)] for x, y in zip(S.centre(z, q), cs)]
            upw = [[(x << nw) % q for x in v] for v in w]
            u = S.centre(S.sub(upw, S.sub(S.mulA(zr), S.mulc(c, t0))), q)
            wi = max(wi, max(abs(x) for v in zr + u for x in v))
            w2 = max(w2, sqrt(sum(x * x for v in zr + u for x in v)))
        print("  depth %2d: largest coefficient %.3f of Z, l2 %.3f of BM/2"
              % (depth, wi / Z, w2 / B))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 24)
    hybrid()
    capcheck()
