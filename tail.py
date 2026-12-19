# Norm and length of honest signatures at depth 1000: python3 tail.py 3000
import hashlib, os, random, sys
from math import sqrt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from toy import Scheme, pick
p, q, siglen = pick()
S = Scheme(p, q, random.Random(7))
t, s = S.keygen()
for _ in range(1000):
    t, s, _, _ = S.rand(t, s)
nv, ln, ok = [], [], 0
for i in range(int(sys.argv[1])):
    mu = hashlib.sha256(b"t%d" % i).digest()
    sig = S.sign(t, s, mu)
    ok += S.verify(t, mu, sig)
    nv.append(S.norm(sig[1], sig[2]) / p["B2"]); ln.append(len(S.enc_sig(sig)))
n = len(nv); m = sum(nv) / n; sd = sqrt(sum((x - m) ** 2 for x in nv) / n)
lm = sum(ln) / n; lsd = sqrt(sum((x - lm) ** 2 for x in ln) / n)
print("%d/%d verify at depth 1000. norm / B2,z mean %.4f deviation %.4f max %.4f, bound %.1f deviations up" % (ok, n, m, sd, max(nv), (1 - m) / sd))
print("length mean %.1f deviation %.2f max %d, %d is %.1f deviations up, %d fit" % (lm, lsd, max(ln), siglen, (siglen - lm) / lsd, sum(x <= siglen for x in ln)))
