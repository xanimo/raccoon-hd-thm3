"""Distance of the polar formula on a finite grid from a rounded gaussian, by enumeration.

ctgauss reads two b-bit signed integers as x = a * 2^-(b-1), accepts 0 < s = x0^2 + x1^2 < 1
and returns round(x_i * sqrt((2 sigma^2 - 1/6) * -ln(s) / s)). For small b every input is
enumerated and the exact distribution of the output pair is compared with two independent
rounded gaussians of variance sigma^2 - 1/12 before rounding. Prints the statistical distance
and the renyi divergence of order 2 minus 1, for the fit against h = 2^-(b-1) and sigma.
Float64 is used for the formula, which misplaces a negligible share of inputs at these sizes.
"""
import sys
import numpy as np
from math import erf, sqrt, log2


def ideal(sig2, K):
    s = sqrt(sig2 - 1 / 12)
    cdf = lambda x: (1 + erf(x / (s * sqrt(2)))) / 2
    return np.array([cdf(k + .5) - cdf(k - .5) for k in range(-K, K + 1)])


def run(b, lg):
    sig2 = 2.0 ** lg
    half = 1 << (b - 1)
    K = int(sqrt(sig2) * sqrt(4 * b * 0.6932) + 3)
    W = 2 * K + 1
    hist = np.zeros(W * W, dtype=np.int64)
    a1 = np.arange(-half, half, dtype=np.float64) / half
    tot = 0
    for a0 in range(-half, half):
        x0 = a0 / half
        s = x0 * x0 + a1 * a1
        m = (s > 0) & (s < 1)
        sm = s[m]
        f = np.sqrt((2 * sig2 - 1 / 6) * -np.log(sm) / sm)
        o0 = np.floor(f * x0 + .5).astype(np.int64) + K
        o1 = np.floor(f * a1[m] + .5).astype(np.int64) + K
        hist += np.bincount(o0 * W + o1, minlength=W * W)
        tot += sm.size
    P = hist / tot
    q = ideal(sig2, K)
    Q = np.outer(q, q).ravel()
    sd = .5 * np.abs(P - Q).sum() + .5 * (1 - Q.sum())
    nz = Q > 0
    r2 = (P[nz] * P[nz] / Q[nz]).sum() - 1
    return sd, r2


if __name__ == "__main__":
    bs = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [8, 9, 10, 11, 12]
    lgs = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [0, 2, 4]
    for lg in lgs:
        for b in bs:
            sd, r2 = run(b, lg)
            print("lg_sigma2 %d b %d: sd 2^%.2f  renyi2-1 2^%.2f" % (lg, b, log2(sd), log2(r2)), flush=True)
