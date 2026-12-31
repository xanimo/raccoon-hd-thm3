#!/usr/bin/env python3
# Evaluates the bounds of tailbound.md for the tight set, or the margin set with RG_SET=margin:
# the chance that an honest signature fails the norm check or does not fit the padded length,
# for a key within the thresholds TH.
#   python3 tailbound.py            the bounds
#   python3 tailbound.py keys 400   how often keys at depth 0 and 1000 meet TH (needs numpy)
#   python3 tailbound.py check 20   the identities the proof uses, on real signatures
import os
import sys
from math import ceil, erfc, exp, log, log1p, pi, sqrt

SET = os.environ.setdefault("RG_SET", "tight")
assert SET in ("tight", "margin", "pow2", "tpow2", "tq30", "tm8")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from estimate import derive, security  # noqa: E402
from toy import Scheme, find_q, pick  # noqa: E402

# key thresholds: |s|, kappa_s, |s|_inf, |x|/2^nu_w, kappa_x, |x|_inf with x = e + delta
TH = dict(s2=55000.0, ks=0.20, sinf=10000, x2=1.38, kx=0.16, xinf=75000 if SET == "tight" else 26000)
if SET == "pow2":  # sigma_t is 64 where the others have 48
    TH.update(s2=73400.0, sinf=13400, xinf=28000)
if SET == "tpow2":  # sigma_t 64, and nu_t 16 with nu_w 19, so |x|/P is the tight set's
    TH.update(s2=73400.0, sinf=13400, x2=1.38, xinf=47000)
if SET == "tq30":  # sigma_t 64, and nu_t 18 with nu_w 20
    TH.update(s2=73400.0, sinf=13400, x2=2.76, xinf=160000)
if SET == "tm8":  # sigma_t 128, k 6, nu_t 17 and nu_w 20
    TH.update(s2=146800.0, sinf=26800, x2=1.516, xinf=94000)
F0 = float(os.environ.get("RG_TIGHT", "1.40" if SET == "tq30" else "1.26" if SET in ("tpow2", "tm8") else "1.15"))
LN2 = log(2)
pick()  # sets the encoding constants of the set


def params(f):
    if SET == "margin":  # table 2's bound, no factor
        q = find_q(29, 18)
        return derive(256, 5, 4, 29, 15, 18, 2 ** 20, 1000, q=q), q
    if SET == "pow2":
        q = find_q(29, 18)
        return derive(256, 5, 4, 29, 15, 18, 2 ** 20, 1000, q=q, sigma_t=64.0, sigma_w=2 ** 20.5), q
    if SET == "tq30":
        q = find_q(30, 20)
        return derive(256, 5, 4, 30, 18, 20, 2 ** 20, 1000, q=q, sigma_t=64.0, sigma_w=2 ** 20.5, tight=f), q
    if SET == "tm8":
        q = find_q(29, 20)
        return derive(256, 6, 4, 29, 17, 20, 2 ** 20, 1000, q=q, sigma_t=128.0, sigma_w=2 ** 20.5, tight=f), q
    if SET == "tpow2":
        q = find_q(29, 19)
        return derive(256, 5, 4, 29, 16, 19, 2 ** 20, 1000, q=q, sigma_t=64.0, sigma_w=2 ** 20.5, tight=f, tau=39,
                      seed=32), q
    q = find_q(29, 20)
    return derive(256, 5, 4, 29, 17, 20, 2 ** 20, 1000, q=q, tight=f), q


def Phi(x):
    return .5 * erfc(-x / sqrt(2))


def integral(f, lo, hi, n=20000):
    h = (hi - lo) / n
    return h * (sum(f(lo + i * h) for i in range(1, n)) + .5 * (f(lo) + f(hi)))


def one_sided(logf, sig, P, width):
    """(1/(sig sqrt(2 pi))) ((1/P) int f + 2 max f) for f = exp(logf) even with one peak a side:
    bounds the sum of point masses of round(N(0, sig^2)) times f over one residue class mod P
    on each side of zero."""
    xs = [width * i / 20000 for i in range(20001)]
    mx = max(logf(x) for x in xs)
    return (2 * integral(lambda x: exp(logf(x)), 0, width) / P + 2 * exp(mx)) / (sig * sqrt(2 * pi))


def norm_bound(f, model=False, th=TH, verbose=False):
    """log2 of the bound on Pr[norm check fails]."""
    p, q = params(f)
    N, k, l, tau = p["N"], p["k"], p["l"], p["tau"]
    P, sw, B2 = 2.0 ** p["nu_w"], p["sigma_w"], p["B2"] ** 2
    nz, nh = N * l, N * k
    eps = 2 * sum(exp(-2 * pi ** 2 * sw ** 2 * j * j / P ** 2) for j in range(1, 6))
    m2 = tau * th["s2"] ** 2 * (1 + (tau - 1) * th["ks"])
    v = sqrt(tau * (th["x2"] * P) ** 2 * (1 + (tau - 1) * th["kx"]))
    vinf = tau * th["xinf"]
    if model:
        pz, ph, y2, yinf = sw ** 2 + 1 / 12, sw ** 2 + P ** 2 / 6, (v + 1.5 * sqrt(nh)) ** 2, vinf + 1.5
    else:
        pz, ph, y2, yinf = sw ** 2 + 1 / 12, sw ** 2 + P ** 2 / 12, (v + (P / 2 + 1.5) * sqrt(nh)) ** 2, vinf + P / 2 + 1.5

    def expo(lam, wrap):
        tz, thh = 2 * lam * pz, 2 * lam * ph
        if tz >= 1 or thh >= 1:
            return 1e9
        b = yinf + 1.5 * P + 1
        T = one_sided(lambda x: -max(x - .5, 0) ** 2 / (2 * sw ** 2) + lam * (x + b) ** 2, sw, P,
                      60 * sw / sqrt(1 - 2 * lam * sw ** 2)) if wrap else 0.0
        return (-lam * B2 + lam * m2 / (1 - tz) - nz / 2 * log1p(-tz)
                + lam * y2 / (1 - thh) - nh / 2 * log1p(-thh) + nh * (log1p(eps) + log1p(T))), T

    best, lb = (0.0, 0.0), 0.0
    for i in range(1, 400):
        lam = i / 400 / (2 * ph)
        e = expo(lam, False)
        if e[0] < best[0]:
            best, lb = e, lam
    e, T = expo(lb, True)
    if verbose:
        print("  f %.3f %s: B^2/P^2 %.0f, eps %.2g, |c s|^2/P^2 <= %.2f, |v|/P <= %.2f, |y|^2/P^2 <= %.0f,"
              % (f, "model" if model else "proved", B2 / P ** 2, eps, m2 / P ** 2, v / P, y2 / P ** 2))
        print("    lambda P^2 %.4f, wrap term T %.3g a coefficient, log2 Pr <= %.1f" % (lb * P ** 2, T, e / LN2))
    return e / LN2


def factor_for(bits, model=False):
    lo, hi = 1.0, 2.0
    while hi - lo > 1e-3:
        mid = (lo + hi) / 2
        if norm_bound(mid, model) <= -bits:
            hi = mid
        else:
            lo = mid
    return hi


def length_bound(f, siglen, th=TH, verbose=False):
    """log2 of the bound on Pr[the encoding does not fit siglen or a coefficient is out of range],
    and the largest encoding of anything that passes the norm check with coefficients in range."""
    p, q = params(f)
    N, k, l, tau = p["N"], p["k"], p["l"], p["tau"]
    P, sw = 1 << p["nu_w"], p["sigma_w"]
    ZK, HK, ZMAX, HMAX = Scheme.ZK, Scheme.HK, Scheme.ZMAX, Scheme.HMAX
    assert ZK >= p["nu_w"]  # the unary part of z is at most |z| / P, of h at most |h|
    nz, nh = N * l, N * k
    fixed = nz * (2 + ZK) + nh * (2 + HK)
    budget = 8 * (siglen - 32) - fixed
    # deterministic: integers u_i >= 0 with sum u_i^2 <= B^2/P^2, largest sum
    beta2 = int(p["B2"] ** 2 // P ** 2)
    left, tot, a = beta2, 0, 0
    while left >= (nz + nh) * (2 * a + 1):
        left -= (nz + nh) * (2 * a + 1)
        a += 1
        tot += nz + nh
    tot += left // (2 * a + 1)
    cap = 32 + ceil((fixed + tot) / 8)
    # z: floor(|m + r| / 2^ZK) is largest in law at |m| = minf
    minf = tau * th["sinf"]
    Z = 1 << ZK
    pr = lambda lo, hi: Phi((hi + .5) / sw) - Phi((lo - .5) / sw)  # round(g) in [lo, hi]
    pz = [pr(-Z + 1 - minf, Z - 1 - minf)] + [pr(j * Z - minf, (j + 1) * Z - minf - 1) + pr(-(j + 1) * Z - minf + 1, -j * Z - minf)
                                              for j in range(1, 40)]
    # h = J - J2 + wrap, J = floor((a + e + P/2)/P), J2 = floor((a - v + j2 + P/2)/P).
    # G[m][t] bounds the log mgf of |J - J2| over every a and every |v| <= beta[m], by buckets
    # of a with J between its values at the bucket's ends.
    b = tau * th["xinf"] + 1
    v2 = tau * (th["x2"] * P) ** 2 * (1 + (tau - 1) * th["kx"])
    nb, ts = 512, [i / 20 for i in range(2, 31, 2)]
    w = P // nb
    beta = [1 + P * i // 32 for i in range(0, 64) if P * i // 32 < b] + [b]
    G = [[0.0] * len(ts) for _ in beta]
    for kk in range(nb):
        a0, a1 = kk * w, (kk + 1) * w - 1
        rows = []
        for n in range(-16, 17):
            full = pr(n * P - P // 2 - a0, n * P + P // 2 - a0 - 1)
            sl = pr((n + 1) * P - P // 2 - a1, (n + 1) * P - P // 2 - a0 - 1)
            rows.append((n, full - sl, sl))
        mg = {}
        for mi, bm in enumerate(beta):
            for j in range((a0 - bm - 1 + P // 2) // P, (a1 + bm + 1 + P // 2) // P + 1):
                if j not in mg:
                    mg[j] = [sum(a_ * exp(t * (abs(n - j) >> HK)) + s_ * exp(t * (max(abs(n - j), abs(n + 1 - j)) >> HK))
                                 for n, a_, s_ in rows) for t in ts]
                G[mi] = [max(x, y) for x, y in zip(G[mi], mg[j])]

    best = (0.0, 0, 0, 0, 0, 0)
    for ti, t in enumerate(ts):
        mz = sum(pj * exp(t * j) for j, pj in enumerate(pz))
        T = one_sided(lambda x: -max(x - .5, 0) ** 2 / (2 * sw ** 2) + (t * (x + b) / P + 2 * t) / 2 ** HK, sw, P, 60 * sw)
        g = [log(G[mi][ti] + T) for mi in range(len(beta))]
        # g(|v_i|) <= A + C v_i^2 with A = g[m0], so the sum over coefficients is at most
        # nh A + C |v|^2; the best m0 is taken
        hv = None
        for m0 in range(len(beta)):
            C = max([(g[mi] - g[m0]) / beta[mi - 1] ** 2 for mi in range(m0 + 1, len(beta))] + [0.0])
            if hv is None or nh * g[m0] + C * v2 < hv[0]:
                hv = (nh * g[m0] + C * v2, m0)
        if verbose and abs(t - .5) < 1e-9:
            print("   at t 0.5: z %.1f, h at v = 0 %.1f, h with v %.1f (m0 %d), budget term %.1f"
                  % (nz * log(mz), nh * g[0], hv[0], hv[1], t * (budget + 1)))
        e = -t * (budget + 1) + nz * log(mz) + hv[0]
        if e < best[0]:
            best = (e, t, mz, exp(g[0]), T, hv[0] - nh * g[0])
    # out of range coefficients
    rng = nz * 2 * Phi(-((ZMAX + 1) * Z - minf - .5) / sw) + nh * 2 * Phi(-((((HMAX + 1) << HK) - 3) * P - b - .5) / sw)
    tot_p = exp(best[0]) + rng
    if verbose:
        print("  fixed bits %d, unary budget at %d bytes %d, deterministic cap %d bytes" % (fixed, siglen, budget, cap))
        print("  t %.2f, mgf z %.4f, h %.4f, wrap %.2g, v term %.1f, log2 Pr[too long] <= %.1f, log2 Pr[out of range] <= %.1f"
              % (best[1], best[2], best[3], best[4], best[5], best[0] / LN2, log(rng) / LN2 if rng > 0 else -1e9))
    return log(tot_p) / LN2, cap


def keys(n):
    import random
    import numpy as np
    p, q, _ = pick()
    P = 1 << p["nu_w"]

    def stats(x):
        x = np.array(x, dtype=np.float64)
        n2, N, best = (x * x).sum(), x.shape[1], 0.0
        for lag in range(1, N):  # <X^lag x, x> in Z[X]/(X^N + 1), summed over the module
            best = max(best, abs((x[:, lag:] * x[:, :-lag]).sum() - (x[:, :lag] * x[:, N - lag:]).sum()))
        return sqrt(n2), best / n2, np.abs(x).max()

    for depth in (0, 1000):
        g, ok, worst = np.random.default_rng(depth + 1), 0, [0.0] * 6
        for i in range(n):
            S = Scheme(p, q, random.Random(1000 * depth + i))
            s = np.rint(g.normal(0, p["sigma_t"], (depth + 1, S.l, S.N))).sum(0).astype(np.int64)
            e = np.rint(g.normal(0, p["sigma_t"], (depth + 1, S.k, S.N))).sum(0).astype(np.int64)
            t = S.add(S.mulA(s.tolist()), e.tolist())
            th = [[(x << S.nt) % q for x in ti] for ti in S.rsh(t, S.nt, S.qt)]
            d = np.array(S.centre(S.sub(th, t), q), dtype=np.int64)
            (a, b, c), (x2, kx, xi) = stats(s), stats(e + d)
            v = (a, b, c, x2 / P, kx, xi)
            worst = [max(u, w) for u, w in zip(worst, v)]
            ok += all(u <= TH[nm] for u, nm in zip(v, ("s2", "ks", "sinf", "x2", "kx", "xinf")))
        print("depth %d: %d of %d keys within the thresholds, largest |s| %.0f kappa_s %.3f |s|_inf %d |x|/P %.3f kappa_x %.3f |x|_inf %d"
              % ((depth, ok, n) + tuple(worst)))


def check(n):
    """On signatures of toy.py at depth 3: P h = R(a + e' + j1) - R(a - v + j2) mod qw P with
    the smaller absolute value on the left, |Y| <= |v| + 1 + P/2, v the integer product
    c (e + delta), and |c x|^2 <= tau |x|^2 (1 + (tau - 1) kappa)."""
    import hashlib
    import random
    from toy import gauss
    p, q, _ = pick()
    rng = random.Random(5)
    S = Scheme(p, q, rng)
    P, N = 1 << S.nw, S.N
    R = lambda x: P * ((x + P // 2) // P)

    def negmul(c, x):
        out = [0] * N
        for i, ci in enumerate(c):
            if ci:
                for j, xj in enumerate(x):
                    if i + j < N:
                        out[i + j] += ci * xj
                    else:
                        out[i + j - N] -= ci * xj
        return out
    s = [gauss(rng, p["sigma_t"], N) for _ in range(S.l)]
    e = [gauss(rng, p["sigma_t"], N) for _ in range(S.k)]
    for _ in range(3):
        s = [[a + b for a, b in zip(x, gauss(rng, p["sigma_t"], N))] for x in s]
        e = [[a + b for a, b in zip(x, gauss(rng, p["sigma_t"], N))] for x in e]
    t = S.add(S.mulA(s), e)
    th = [[(x << S.nt) % q for x in ti] for ti in S.rsh(t, S.nt, S.qt)]
    d = S.centre(S.sub(th, t), q)
    x = [[a + b for a, b in zip(ei, di)] for ei, di in zip(e, d)]
    assert max(abs(v) for di in d for v in di) <= (1 << (S.nt - 1)) + 1
    x2 = sum(v * v for xi in x for v in xi)
    kap = max(abs(sum(u * v for xi in x for u, v in zip(negmul([0] * lag + [1] + [0] * (N - lag - 1), xi), xi)))
              for lag in range(1, N)) / x2
    worst = 0.0
    for i in range(n):
        mu = hashlib.sha256(b"c%d" % i).digest()
        r = [gauss(rng, p["sigma_w"], N) for _ in range(S.l)]
        e2 = [gauss(rng, p["sigma_w"], N) for _ in range(S.k)]
        a = S.mulA(r)
        w = S.rsh(S.add(a, e2), S.nw, S.qw)
        ch = S.chash(t, mu, w)
        c = S.chal(ch)
        z = [[u + v for u, v in zip(xx, yy)] for xx, yy in zip(S.centre(S.mulc(c, s), q), r)]
        h = S.centre(S.sub(w, S.rsh(S.X(t, c, z), S.nw, S.qw), S.qw), S.qw)
        assert S.verify(t, mu, (ch, z, h))
        v = [negmul(c, xi) for xi in x]
        v2 = sum(u * u for vi in v for u in vi)
        assert v2 <= S.tau * x2 * (1 + (S.tau - 1) * kap)
        worst = max(worst, v2 / (S.tau * x2 * (1 + (S.tau - 1) * kap)))
        for ai, ei, vi, hi in zip(a, e2, v, h):
            for aa, ee, vv, hh in zip(ai, ei, vi, hi):
                j1 = 1 if aa + ee < 0 else (-1 if aa + ee >= q else 0)
                j2 = 1 if aa - vv < 0 else (-1 if aa - vv >= q else 0)
                X, Y = R(aa + ee + j1) - aa, R(aa - vv + j2) - aa
                assert (P * hh - (X - Y)) % (S.qw * P) == 0 and abs(P * hh) <= abs(X - Y)
                assert abs(Y) <= abs(vv) + 1 + P // 2
    print("identities held on %d signatures, kappa_x %.3f, largest |c x|^2 over its bound %.3f" % (n, kap, worst))


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "check":
        check(int(sys.argv[2]))
        sys.exit(0)
    if len(sys.argv) > 2 and sys.argv[1] == "keys":
        keys(int(sys.argv[2]))
        sys.exit(0)
    print("thresholds", TH)
    if SET in ("margin", "pow2"):
        print("norm check at table 2's bound:")
        norm_bound(1.0, verbose=True)
        norm_bound(1.0, model=True, verbose=True)
        print("length:")
        for L in (3736, 3752, 3768, 3784):
            lp, cap = length_bound(1.0, L, verbose=(L == 3752))
            print("  padded to %d: log2 Pr[does not encode] <= %.1f" % (L, lp))
        sys.exit(0)
    p0, _ = params(F0)
    P0 = 2.0 ** p0["nu_w"]
    vz = p0["sigma_w"] ** 2 + p0["tau"] * p0["sigma_t"] ** 2 * 1001
    vh = vz + p0["tau"] * 4.0 ** p0["nu_t"] / 12 + P0 ** 2 / 6
    print("heuristic for comparison with tail.py: norm / B mean %.4f deviation %.4f"
          % (1 / F0, sqrt(2 * (256 * p0["l"] * vz ** 2 + 256 * p0["k"] * vh ** 2)) / (2 * p0["B2"] ** 2 / F0)))
    print("norm check at the factor %.3f:" % F0)
    a = norm_bound(F0, verbose=True)
    b = norm_bound(F0, model=True, verbose=True)
    for bits in (64, 128):
        for model in (False, True):
            f = factor_for(bits, model)
            p, q = params(f)
            bk, bh, bs = security(p)
            print("2^-%d %s: factor %.3f, estimate.py bits key %.0f hint %.0f msis %.0f, B_MSIS/q %.3f"
                  % (bits, "model" if model else "proved", f, .292 * bk, .292 * bh, .292 * bs, p["BM"] / q))
    print("length at factor %.3f:" % F0)
    for L in ((3480, 3496, 3512, 3520, 3528) if SET == "tight" else (3528, 3544, 3560, 3576, 3592) if SET == "tq30"
              else (3592, 3608, 3624, 3640, 3656, 3672) if SET == "tm8"
              else (3608, 3624, 3640, 3656, 3672)):
        lp, cap = length_bound(F0, L, verbose=(L == 3480))
        print("  padded to %d: log2 Pr[does not encode] <= %.1f" % (L, lp))
