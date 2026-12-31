#!/usr/bin/env python3
# Checks sign.cpp's output with toy.py's verifier and encoder, and its samplers' deviations.
#
#   RG_SET=tight python3 test_sign.py vectors full [samples]
#
# vectors and full come from `sign vec`, samples from `sign samples`.
import os
import random
import sys
from math import sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import toy  # noqa: E402

p, q, toy.SIGLEN = toy.pick()
S = toy.Scheme(p, q, random.Random(0))


def decode(raw):
    """The inverse of enc_sig, without its checks."""
    acc, pos, out = int.from_bytes(raw[32:], "little"), 0, []
    for cnt, k in ((S.l, S.ZK), (S.k, S.HK)):
        v = []
        for _ in range(cnt):
            vi = []
            for _ in range(S.N):
                neg = (acc >> pos) & 1
                a = (acc >> (pos + 1)) & ((1 << k) - 1)
                pos += 1 + k
                hi = 0
                while (acc >> pos) & 1:
                    hi += 1
                    pos += 1
                pos += 1
                a |= hi << k
                vi.append(-a if neg else a)
            v.append(vi)
        out.append(v)
    return raw[:32], out[0], out[1]


ok = n = 0
ratios, tries, depths = [], 0, set()
for lv, lf in zip(open(sys.argv[1]), open(sys.argv[2])):
    key, mu, raw, _ = lv.split()
    key, mu, raw = bytes.fromhex(key), bytes.fromhex(mu), bytes.fromhex(raw)
    th, nsq, tr, dd = lf.split()
    t = [[int(th[8 * (i * S.N + j):8 * (i * S.N + j) + 8], 16) for j in range(S.N)] for i in range(S.k)]
    if key[:S.SEED] != S.seed:
        S.seed = key[:S.SEED]
        S.A = [[S.expand(i, j) for j in range(S.l)] for i in range(S.k)]
    sig = decode(raw)
    good = S.enc_key(t) == key and S.verify(t, mu, sig) and S.enc_sig(sig, toy.SIGLEN) == raw
    good = good and sum(x * x for zi in sig[1] for x in zi) + 4 ** S.nw * sum(x * x for hi in sig[2] for x in hi) == int(nsq)
    ok += good
    n += 1
    ratios.append(sqrt(int(nsq)) / p["B2"])
    tries += int(tr)
    depths.add(int(dd))
m = sum(ratios) / n
sd = sqrt(sum((x - m) ** 2 for x in ratios) / n)
print("%d/%d verify and re-encode under toy.py, depths %d..%d, %d attempts" % (ok, n, min(depths), max(depths), tries))
print("norm / B2,z: mean %.4f, deviation %.4f, max %.4f" % (m, sd, max(ratios)))
if len(sys.argv) > 3:
    xs = {"t": [], "w": []}
    for line in open(sys.argv[3]):
        a, b = line.split()
        xs[a].append(int(b))
    for name, target in (("t", p["sigma_t"]), ("w", p["sigma_w"])):
        v = xs[name]
        mean = sum(v) / len(v)
        dev = sqrt(sum(x * x for x in v) / len(v))
        print("sigma_%s: %d samples, mean %.3f, deviation %.4f, target %.4f, ratio %.5f, max |x| / sigma %.2f"
              % (name, len(v), mean, dev, target, dev / target, max(abs(x) for x in v) / target))
sys.exit(ok != n)
