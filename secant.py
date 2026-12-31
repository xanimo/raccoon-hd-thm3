#!/usr/bin/env python3
# Pretzel's secant sum (eprint 2026/2970, section 2.3) measured on honest signatures.
#
# Their reduction inverts the partial dephasing of an auxiliary MLWE phase instead of
# requiring it to be almost undisturbed, and pays a factor kappa = 2^Lambda with
#
#     Lambda(xi) = sum over coefficients of 2 t_i log2 sec(2 pi xi_i / q),
#
# t_i the CBD parameter of the auxiliary error on that block. Their verifier checks
# this sum because an l2 bound alone does not cap it, log2 sec blowing up at q/4.
# Ours is capped already by the l2 bound together with the encoder's coefficient cap.
import os
import random
import sys
from math import cos, log2, pi

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import toy  # noqa: E402

T_AUX = int(os.environ.get("RG_TAUX", "8"))   # CBD parameter, deviation sqrt(t/2)


def lsec(x, q):
    a = 2 * pi * x / q
    return float("inf") if abs(a) >= pi / 2 - 1e-12 else -log2(abs(cos(a)))


def main(runs):
    rng = random.Random(1)
    p, q, _ = toy.pick()
    S = toy.Scheme(p, q, rng)
    t, s = S.keygen()
    nw = p["nu_w"]
    vals, seen = [], 0
    for i in range(runs):
        mu = b"m%d" % i
        ch, z, h = S.sign(t, s, mu)
        assert S.verify(t, mu, (ch, z, h))
        cs = [x for zi in S.centre(z, q) for x in zi]
        cs += [x << nw for hi in h for x in hi]
        vals.append(sum(2 * T_AUX * lsec(x, q) for x in cs))
        seen = max(seen, max(abs(x) for x in cs))
    B, cap = float(p["B2"]), (toy.Scheme.ZMAX + 1) << toy.Scheme.ZK
    nmax = int(B * B / (cap * cap))
    print("%s: q = %d, B2/q = %.4f, auxiliary CBD t = %d, deviation %.2f"
          % (os.environ.get("RG_SET", "default"), q, B / q, T_AUX, (T_AUX / 2) ** .5))
    print("encoder coefficient cap %d, which is %.3f of q/4" % (cap, cap / (q / 4)))
    print("largest honest coefficient %d, %.4f of q/4" % (seen, seen / (q / 4)))
    print("honest Lambda over %d signatures: min %.2f mean %.2f max %.2f"
          % (runs, min(vals), sum(vals) / len(vals), max(vals)))
    print("worst the two bounds allow: %d coefficients at the cap, Lambda = %.1f"
          % (nmax, nmax * 2 * T_AUX * lsec(cap, q)))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 24)
