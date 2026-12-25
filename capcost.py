#!/usr/bin/env python3
# What the depth cap of ckd.md costs: the msis bound of the working set with the tweak term
# at n = D^2, since hd_ckd charges a chain of D tweaks at tau·D·(bs + be) and estimate.py has
# tau·sqrt(n)·(bs + be), and the smallest spend at the same N, k, l and widths.
from estimate import derive, lwe_block, security, sis_block

BDD = 10
W = dict(sigma_t=64.0, sigma_w=2 ** 20.5)
print("working set:")
for D in (31, 16, 8, 4, 1):
    p = derive(256, 5, 4, 29, 17, 19, 2 ** 20, D * D, q=531628033, tight=1.26, **W)
    print("  D %2d  B_MSIS/q %.4f  msis block %d  key %d + signature %d" % (D, p["BM"] / p["q"], security(p)[2], p["key"], p["sig"]))
print("smallest spend with msis and hints at 128 bits:")
for D in (31, 8, 4, 1):
    best = None
    for qbits in (27, 28, 29, 30):
        q = 2 ** qbits + 1
        bh = lwe_block(1024, 1280, q, derive(256, 5, 4, qbits, 4, 4, 2 ** 20, D * D, q=q, **W)["sigma"])
        if (bh - BDD) * .292 < 128 or lwe_block(1024, 1280, q, 64.0) * .292 < 128:
            continue
        for nu_w in range(14, 24):
            for nu_t in range(10, 24):
                p = derive(256, 5, 4, qbits, nu_t, nu_w, 2 ** 20, D * D, q=q, tight=1.26, **W)
                bs = None if p["BM"] >= q else sis_block(1280, 2560, q, p["BM"])
                if bs is None or bs * .292 < 128:
                    break
                if best is None or p["spend"] < best[0]:
                    best = (p["spend"], qbits, nu_t, nu_w, bs)
    print("  D %2d  %d bytes at q 2^%d, nu_t %d, nu_w %d, msis block %d" % ((D,) + best))
