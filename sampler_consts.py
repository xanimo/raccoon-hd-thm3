# constants of sampler-distance.md, in units of sigma^2 h^2
import sys
from math import pi, exp, log, sqrt

# input bits: 128 by default, 64 as the only argument
B = int(sys.argv[1]) if len(sys.argv) > 1 else 128
h = 2.0 ** -(B - 1)
dl = 0.5 + 2.0 ** -21 if B == 128 else 2.0 ** -65     # delta / h
smin, smax = 64.0, 2.0 ** 48
sl = 1 + 1e-9                    # absorbs (1 + 2 delta), (1 - 9h)^-2 and the like

R1 = 18.8 if B == 128 else 13.3  # near cells have a <= R1 sigma'
sp = sqrt(smin ** 2 - 1 / 12)
v = exp(sqrt(2) * sl * (2 * R1 * sp + sqrt(2) * sl) / (4 * sp * sp))
print("v      %.4f   v^2 %.4f" % (v, v * v))
print("rho(R1)^2 / h^2  %.3f" % (exp(-R1 * R1 / 2) / h ** 2))
print("R_h / sigma'     %.3f" % sqrt(4 * (B - 1) * log(2)))

# shell k = |c|_inf >= 1: a >= k - 1/2 - delta >= 0.4999 k, b <= sqrt2 (k + 1/2 + delta) <= 2.1215 k
qa, qb = 0.4999, 2.1215
q = (qb / qa) ** 2
M = R1 * smax + 1                # shells up to M, 8k cells each
H = 1 + log(M)                   # sum of 1/k
first = 2 * v * v * (1 + q) ** 2 / qa ** 2 * 8 * H
cells = (2 * (R1 + 1 / smin) + 1 / smin) ** 2      # (2M + 1)^2 / sigma^2
mid = 2 * v * v * (1 + q) * q * cells
# sum over shells of 8k * v^2 q b^2 / (2 sigma'^2), b <= qb k, sum k^3 <= (M + 1)^4 / 4
third = 8 * v * v * q * qb ** 2 / 2 * (R1 + 2 / smin) ** 4 / 4 * (smin / sp) ** 2
S = first + mid + third
print("sum Lambda^2/A   %.3e  (%.2e %.2e %.2e)" % (S, first, mid, third))

coef = 2 / pi * 3 * 16 ** 2 * sl
T1 = coef * S
T2 = 2 / pi * 3 * 17 ** 2 * 2 * v * v * 8 * (1 + (B - 1) * log(2))
T3 = 6 / pi * (8 * dl * v * v) ** 2 * pi / smin ** 2
eps = 10.2                       # (16 ceil(2/h) + 1) h^2 / pi, in units of h
T4 = 2 / pi * eps ** 2 * pi / smin ** 2
T5 = (17 / 16 * R1) ** 2
lam0 = 2.0001 * (1 + 2.001 + 0.001)
b0 = 32 + 16 * lam0 + 1         # circle in 4 ceil(2/h) pieces, square in 4 ceil(lam0/h)
T6 = 2 / pi * sl * b0 ** 2 / 0.49
T7 = exp(-R1 * R1 / 2) / h ** 2 / smin ** 2
tot = T1 + T2 + T3 + T4 + T5 + T6 + T7
for n, t in zip("1234567", (T1, T2, T3, T4, T5, T6, T7)):
    print("T%s  %.3e" % (n, t))
print("b0 h  %.1f" % b0)
print("total %.3e = 2^%.2f" % (tot, log(tot) / log(2)))
