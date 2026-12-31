#!/usr/bin/env python3
# The loss of the linear-loss reduction of eprint 2026/3637 (Liu) at our parameters,
# against the hardness of the auxiliary MLWE instance that reduction targets.
#
# Their width sigma is the theta convention of their (6), p(j) proportional to
# exp(-pi j^2 / sigma^2), so the standard deviation a lattice estimate wants is not
# sigma. The first block reproduces their Dilithium-2 row as a check on (6) and (15).
#
# Their r is the radius of the set of valid responses over q, which for Dilithium is
# the verifier's own bound. Ours is read from the set RG_SET selects.
import os
import sys
from math import exp, log, pi, sinh, sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from estimate import lwe_block  # noqa: E402
import toy  # noqa: E402

MROWS, LCOLS = 5, 10   # rows of [A | I | -t] and polynomials of (z, u, c)


def stddev(sigma):
    """s of their (6), the deviation of the discrete gaussian of width sigma."""
    num = den = 0.0
    j = 0
    while True:
        w = exp(-pi * j * j / sigma ** 2)
        den += w if j == 0 else 2 * w
        num += 0.0 if j == 0 else 2 * j * j * w
        if j > 4 and w < 1e-30 * den:
            return sqrt(num / den)
        j += 1


def width(s):
    """The sigma whose deviation is s, by bisection."""
    lo, hi = 1e-3, 1e3
    for _ in range(200):
        mid = (lo + hi) / 2
        if stddev(mid) < s:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def lam(sigma, r):
    """Their (15): 8 pi^2 r^2 times the sum over odd h of h / sinh(pi h / sigma^2)."""
    t = 0.0
    for h in range(1, 4001, 2):
        x = pi * h / sigma ** 2
        if x > 700:
            break
        t += h / sinh(x)
    return 8 * pi ** 2 * r ** 2 * t


def check():
    """Their table 2 gives Dilithium-2 K = 2^14.409312 at s = 0.413218."""
    sig = width(0.413218)
    r = sqrt(14.409312 * log(2) / lam(sig, 1.0))
    naive = sqrt(256 * 9) * 2 ** 17 / 8380417
    print("their dilithium-2 row: s = 0.413218, so sigma = %.6f" % sig)
    print("  the r giving K = 2^14.409312 is %.4f, against the verifier's own" % r)
    print("  sqrt(n l) gamma1 / q = %.4f" % naive)


def table():
    p, q, _ = toy.pick()
    b2, bm = float(p["B2"]), float(p["BM"])
    r = (bm / 2) / q
    print("\n%s: q = %d, verifier B2/q = %.4f, B_MSIS/q = %.4f"
          % (os.environ.get("RG_SET", "default"), q, b2 / q, bm / q))
    print("the self-target radius is half of B_MSIS, so r = %.4f" % r)
    print("secret %d coefficients, samples %d" % (256 * MROWS, 256 * LCOLS))
    print("%-8s %-8s %-10s %-8s %s" % ("sigma", "s", "log2 K", "blocks", "mlwe bits"))
    for sigma in (0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0):
        s = stddev(sigma)
        b = lwe_block(256 * MROWS, 256 * LCOLS, q, s)
        print("%-8.3f %-8.4f %-10.1f %-8d %.1f"
              % (sigma, s, lam(sigma, r) / log(2), b, 0.292 * b))


if __name__ == "__main__":
    check()
    table()
