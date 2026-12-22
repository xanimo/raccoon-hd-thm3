"""The tail behind Pr[an issued tweak is large], for the rounded gaussian the signer samples.

X = round(sigma*g) is sub-gaussian with proxy v when E exp(lam*X) <= exp(lam^2 v/2) for all lam.
|X - sigma*g| <= 1/2 gives ln E exp(lam*X) <= lam^2 sigma^2/2 + |lam|/2, so the ratio
2 ln M(lam)/lam^2 is at most sigma^2 + 1/4 for |lam| >= 4, and below 4 it is computed on a grid
from the exact probabilities. A sum of n independent tweaks has proxy n*v a coordinate, and for
d independent coordinates of proxy V
  Pr[|x|_2 > c sqrt(V d)] <= (c^2 exp(1 - c^2))^(d/2).
The bounds of estimate.py are bs = e^(1/4) sigma sqrt(n) sqrt(N l), be likewise with k.
The grid is numerical and is not a proof.
"""
import sys
from mpmath import mp, mpf, erf, exp, log, sqrt

mp.dps = 60


def proxy(sigma, steps=400):
    K = int(14 * sigma)
    cdf = lambda x: (1 + erf(x / (sigma * sqrt(2)))) / 2
    p = {k: cdf(k + mpf(1) / 2) - cdf(k - mpf(1) / 2) for k in range(-K, K + 1)}
    best = mpf(0)
    for i in range(1, steps + 1):
        lam = mpf(4) * i / steps
        if lam * K > 300:
            break
        M = sum(pk * exp(lam * k) for k, pk in p.items())
        best = max(best, 2 * log(M) / lam ** 2)
    return max(best, mpf(sigma) ** 2 + mpf(1) / 4)


def tail_bits(sigma, d):
    v = proxy(sigma)
    c2 = exp(mpf(1) / 2) * sigma ** 2 / v
    return float(v), float((d / 2) * (log(c2) + 1 - c2) / log(2))


if __name__ == "__main__":
    N, k, l = 256, 5, 4
    for sigma in (48, 64):
        v, bs = tail_bits(mpf(sigma), N * l)
        _, be = tail_bits(mpf(sigma), N * k)
        print("sigma_t %d: proxy %.4f (sigma^2 %d), Pr[|s'| > bs] <= 2^%.1f, Pr[|e'| > be] <= 2^%.1f"
              % (sigma, v, sigma * sigma, bs, be))
