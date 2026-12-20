#!/usr/bin/env python3
# Writes cdt.h for sign.cpp: cumulative tables at 128 bits for two discrete gaussians over Z,
# one at sigma_t and one at the base deviation of the chain z <- k z + y that reaches sigma_w.
#
#   python3 cdt.py > cdt.h
#
# A table holds C[i] = floor(2^128 P(|x| <= i)) and a sample is the number of entries a uniform
# 128-bit u is at or above, with a uniform sign. The chain's base deviation is
# sigma_w / sqrt(F) with F = 1 + k4^2 (1 + k3^2 (1 + k2^2 (1 + k1^2))), so the variance of the
# sum of the ideal base gaussians is sigma_w^2. Each step is a sum k x1 + x2 with both
# parameters s = sigma sqrt(2 pi) at least sqrt(2) k eta_eps(Z).
import os
import sys
from decimal import Decimal, getcontext

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import toy  # noqa: E402

getcontext().prec = 90
PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899")
KS = (13, 13, 13, 13)


def table(sigma):
    two = 2 * sigma * sigma
    rho = [Decimal(1)]
    i = 1
    while True:
        v = (-(Decimal(i * i) / two)).exp()
        # stop once the rest of the tail is below 2^-136 of the mass
        if v * sigma * 4 < Decimal(2) ** -136:
            break
        rho.append(2 * v)
        i += 1
    tot = sum(rho)
    out, cum = [], Decimal(0)
    for r in rho:
        cum += r
        out.append(min(int(cum / tot * 2 ** 128), 2 ** 128 - 1))
    while len(out) > 1 and out[-2] == 2 ** 128 - 1:
        out.pop()
    var = sum(Decimal(i * i) * r for i, r in enumerate(rho)) / tot
    return out, var


def emit(name, tab):
    print("static const int %s_N = %d;" % (name, len(tab)))
    print("static const unsigned long long %s[%d][2] = {" % (name, len(tab)))
    for c in tab:
        print("    {0x%016xULL, 0x%016xULL}," % (c >> 64, c & (2 ** 64 - 1)))
    print("};")


p, _, _ = toy.pick()
st, sw = Decimal(p["sigma_t"]), Decimal(p["sigma_w"])
F = Decimal(1)
for k in KS:
    F = 1 + k * k * F
s0 = sw / F.sqrt()
tt, vt = table(st)
tw, vw = table(s0)
# eps of one step: s0 sqrt(2 pi) = sqrt(2) k eta, and eps = 2 / (exp(pi eta^2) - 2)
eta2 = s0 * s0 * PI / max(KS) ** 2
eps = 2 / ((PI * eta2).exp() - 2)
print("// written by cdt.py, do not edit")
print("// sigma_t = %s, variance of the table %s" % (st, str(vt)[:40]))
print("// sigma_w = %s" % sw)
print("// chain k = %s, F = %s, base deviation %s" % (KS, F, str(s0)[:44]))
print("// variance of the base table %s, of the chain %s (sigma_w^2 = %s)"
      % (str(vw)[:40], str(vw * F)[:40], str(sw * sw)[:40]))
print("// smoothing: eta^2 = %s, eps = 2^%.1f a step" % (str(eta2)[:12], float(eps.ln() / Decimal(2).ln())))
print("static const int CHAIN_K[%d] = {%s};" % (len(KS), ", ".join(map(str, KS))))
print("static const int CHAIN_N = %d;" % len(KS))
emit("CDT_T", tt)
emit("CDT_W", tw)
