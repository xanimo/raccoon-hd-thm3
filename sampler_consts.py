# the bound of pair_join (Join.lean) in units of sigma'^2 h^2, with the choices of pair_bound
import sys
from math import pi, exp, log, sqrt, ceil

# input bits: 128 by default, 64 as the only argument. lean has 128 only.
B = int(sys.argv[1]) if len(sys.argv) > 1 else 128
h = 2.0 ** -(B - 1)
lnN = (B - 1) * log(2)
dl = 0.5 + 2.0 ** -21 if B == 128 else 2.0 ** -65     # delta / h
cM = 19 if B == 128 else 13.3    # M = ceil(cM sigma') + 1, cM^2 >= 4 ln N
V, eta = 2.0, 0.1
q, qa = 18.11, 8.04              # b^2 <= q a^2 and |c|^2 <= qa a^2, cell_facts
assert cM * cM >= 4 * lnN and exp(-cM * cM / 2) <= h * h


def parts(sigma):
    w = sigma * sigma - 1 / 12
    M = ceil(cM * sqrt(w)) + 1
    HM, HN = 1 + log(M), 1 + lnN
    assert M * M <= 400 * w and exp((4.008 * M + 0.51) / (2 * w)) <= V
    c0 = 2 / (pi * (1 - 11 * h) ** 2)
    lat = lambda H: 4 * H + 2 * H * H
    SG = (1 + q) ** 2 * qa * lat(HM) \
        + (2 * M + 1) ** 2 * ((1 + q) * q / w + q * (M + 0.5) ** 2 / (2 * w * w))
    lip = c0 * (1 + eta) * 256 * 2 * V * SG
    hit = c0 * 2 * (1 + 1 / eta) * (4 * 578 * V * lat(HN) + 64 * dl * dl * V * V * pi / w)
    unhit = 57 / pi * (2 * M + 1) ** 2 * 2 * (M + 0.5) ** 2 / (w * w)
    zero = c0 * (16 * 11 + 16 * 2 + h + 8 * dl / (2 * w)) ** 2 * 16 * exp(1 / (8 * w))
    rest = 2 * c0 * 121 * pi / w + 4 / (pi * w)
    return lip, hit, unhit, zero, rest


for s in (64.0, 2.0 ** 20.5, 2.0 ** 48):
    p = parts(s)
    print("sigma 2^%-5.1f lip %.3e hit %.3e unhit %.3e zero %.3e rest %.1e  total %.3e = 2^%.2f"
          % ((log(s) / log(2),) + p + (sum(p), log(sum(p)) / log(2))))
if B == 128:
    # the bounds of big_num (Big.lean)
    t = 0.65 * (1.76e10 + 1.7e9 + 1) + 0.65 * (1.5e6 + 1) + 2.5e7 + 1
    print("big_num %.3e = 2^%.2f, against 2^35 = %.3e" % (t, log(t) / log(2), 2.0 ** 35))
