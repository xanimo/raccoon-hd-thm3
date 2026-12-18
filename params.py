#!/usr/bin/env python3
# The bounds of table 2 at the parameters of p-11/lattice-hd-wallets thrc_core.py, with and without the slack.
from math import exp, log2, sqrt

q = 562949953438721
N, k, l, nu_t, nu_w, tau, sigma_t, sigma_w, n = 256, 9, 9, 35, 38, 23, 2**7, 2**40, 1000
Nk, Nkl = sqrt(N * k), sqrt(N * (k + l))

print("q mod 2^nu_w = %d, q mod 2^nu_t = %d" % (q % 2**nu_w, q % 2**nu_t))
B2 = exp(.25) * (sqrt(n + 1) * tau * sigma_t + sigma_w) * Nkl + (tau * 2**nu_t + 2**(nu_w + 1)) * Nk
extra = sqrt(tau) + (tau * 2**nu_t + 2**(nu_w + 1)) * Nk
print("B2,z %.4e = 2^%.2f, B_MSIS %.4e, B_MSIS/q %.3f, B_MSIS*sqrt(Nk)/q %.2f"
      % (B2, log2(B2), 2 * (B2 + extra), 2 * (B2 + extra) / q, 2 * (B2 + extra) * Nk / q))
se = tau * exp(.25) * sigma_t * sqrt(n) * (sqrt(N * l) + sqrt(N * k))
for name, f in (("any key", 3), ("keys with no coefficient that wraps", 1)):
    D = se + (f * tau * 2**nu_t + 2**(nu_w + 1)) * Nk
    BM = 2 * (B2 + D + extra)
    print("%s: delta %.4e, B+delta %.4e, B_MSIS %.4e, B_MSIS/q %.3f" % (name, D, B2 + D, BM, BM / q))
