#!/usr/bin/env python3
# A toy Raccoon-G with RandPK at a parameter set from estimate.py, to check that honest
# signatures verify, to measure sizes, and to evaluate the bound of raccoon_residual on real
# signatures. Not constant time, floating-point gaussians, not for keys that matter.
import hashlib
import random
import os
import sys
from math import e, exp, log2, pi, sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from estimate import derive, security  # noqa: E402


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_q(bits, nu):
    """The prime a*2^nu + 1 nearest 2^bits from below, so q mod 2^nu' = 1 for every nu' <= nu."""
    a = 2 ** (bits - nu)
    while not is_prime(a * 2 ** nu + 1):
        a -= 1
    return a * 2 ** nu + 1


class Ring:
    def __init__(self, N, q):
        self.N, self.q = N, q
        g = 2
        while pow(g, (q - 1) // 2, q) == 1 or pow(pow(g, (q - 1) // (2 * N), q), N, q) != q - 1:
            g += 1
        self.psi = pow(g, (q - 1) // (2 * N), q)
        self.tw = [pow(self.psi, i, q) for i in range(N)]
        ipsi = pow(self.psi, q - 2, q)
        ninv = pow(N, q - 2, q)
        self.itw = [pow(ipsi, i, q) * ninv % q for i in range(N)]
        self.w = pow(self.psi, 2, q)
        self.iw = pow(self.w, q - 2, q)

    def _fft(self, a, w):
        N, q = self.N, self.q
        a = a[:]
        j = 0
        for i in range(1, N):
            bit = N >> 1
            while j & bit:
                j ^= bit
                bit >>= 1
            j |= bit
            if i < j:
                a[i], a[j] = a[j], a[i]
        ln = 2
        while ln <= N:
            wl = pow(w, N // ln, q)
            for i in range(0, N, ln):
                x = 1
                for k in range(ln // 2):
                    u, v = a[i + k], a[i + k + ln // 2] * x % q
                    a[i + k], a[i + k + ln // 2] = (u + v) % q, (u - v) % q
                    x = x * wl % q
            ln <<= 1
        return a

    def ntt(self, a):
        return self._fft([x * t % self.q for x, t in zip(a, self.tw)], self.w)

    def intt(self, a):
        return [x * t % self.q for x, t in zip(self._fft(a, self.iw), self.itw)]


def gauss(rng, sigma, n):
    return [round(rng.gauss(0, sigma)) for _ in range(n)]


class Scheme:
    def __init__(self, p, q, rng):
        self.p, self.q, self.rng = p, q, rng
        self.N, self.k, self.l = p["N"], p["k"], p["l"]
        self.nt, self.nw, self.tau = p["nu_t"], p["nu_w"], p["tau"]
        self.qt, self.qw = q >> self.nt, q >> self.nw
        self.R = Ring(self.N, q)
        self.A = [[[rng.randrange(q) for _ in range(self.N)] for _ in range(self.l)] for _ in range(self.k)]

    def mulA(self, v):
        vh = [self.R.ntt([x % self.q for x in vi]) for vi in v]
        out = []
        for row in self.A:
            acc = [0] * self.N
            for a, b in zip(row, vh):
                for i in range(self.N):
                    acc[i] = (acc[i] + a[i] * b[i]) % self.q
            out.append(self.R.intt(acc))
        return out

    def mulc(self, c, v):
        ch = self.R.ntt([x % self.q for x in c])
        return [self.R.intt([a * b % self.q for a, b in zip(ch, self.R.ntt([x % self.q for x in vi]))]) for vi in v]

    def rsh(self, v, nu, qn):
        return [[((x + (1 << (nu - 1))) >> nu) % qn for x in vi] for vi in v]

    def centre(self, v, m):
        return [[((x + m // 2) % m) - m // 2 for x in vi] for vi in v]

    def add(self, a, b, m=None):
        m = m or self.q
        return [[(x + y) % m for x, y in zip(ai, bi)] for ai, bi in zip(a, b)]

    def sub(self, a, b, m=None):
        m = m or self.q
        return [[(x - y) % m for x, y in zip(ai, bi)] for ai, bi in zip(a, b)]

    def chal(self, t, mu, w):
        h = hashlib.shake_256(repr((t, mu, w)).encode()).digest(64)
        r = random.Random(h)
        c = [0] * self.N
        for i in r.sample(range(self.N), self.tau):
            c[i] = r.choice((1, -1))
        return c

    def keygen(self):
        s = [gauss(self.rng, self.p["sigma_t"], self.N) for _ in range(self.l)]
        e_ = [gauss(self.rng, self.p["sigma_t"], self.N) for _ in range(self.k)]
        return self.add(self.mulA(s), e_), s

    def rand(self, t, s):
        s2 = [gauss(self.rng, self.p["sigma_t"], self.N) for _ in range(self.l)]
        e2 = [gauss(self.rng, self.p["sigma_t"], self.N) for _ in range(self.k)]
        return self.add(self.add(t, self.mulA(s2)), e2), [[a + b for a, b in zip(x, y)] for x, y in zip(s, s2)], s2, e2

    def X(self, t, c, z):
        th = [[(x << self.nt) % self.q for x in ti] for ti in self.rsh(t, self.nt, self.qt)]
        return self.sub(self.mulA(z), self.mulc(c, th))

    def sign(self, t, s, mu):
        r = [gauss(self.rng, self.p["sigma_w"], self.N) for _ in range(self.l)]
        e2 = [gauss(self.rng, self.p["sigma_w"], self.N) for _ in range(self.k)]
        w = self.rsh(self.add(self.mulA(r), e2), self.nw, self.qw)
        c = self.chal(t, mu, w)
        z = [[a + b for a, b in zip(x, y)] for x, y in zip(self.centre(self.mulc(c, s), self.q), r)]
        y = self.rsh(self.X(t, c, z), self.nw, self.qw)
        return c, z, self.centre(self.sub(w, y, self.qw), self.qw)

    def norm(self, z, h):
        return sqrt(sum(x * x for zi in self.centre(z, self.q) for x in zi)
                    + 4 ** self.nw * sum(x * x for hi in h for x in hi))

    def commit(self, t, sig):
        c, z, h = sig
        return self.add(self.rsh(self.X(t, c, z), self.nw, self.qw), h, self.qw)

    def verify(self, t, mu, sig):
        return sig[0] == self.chal(t, mu, self.commit(t, sig)) and self.norm(sig[1], sig[2]) <= self.p["B2"]


def l2(v, m):
    return sqrt(sum((((x + m // 2) % m) - m // 2) ** 2 for vi in v for x in vi))


def entropy(xs):
    n, c = len(xs), {}
    for x in xs:
        c[x] = c.get(x, 0) + 1
    return -sum(v / n * log2(v / n) for v in c.values())


if __name__ == "__main__":
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(1)
    q = find_q(30, 19)
    p = derive(256, 5, 4, 30, 16, 19, 2 ** 20, 1000, q=q)
    print("q = %d = %d * 2^19 + 1, prime, q mod 512 = %d" % (q, (q - 1) >> 19, q % 512))
    bk, bh, bs = security(p)
    print("mlwe key %d (%.0f bits), mlwe with hints %d (%.0f bits), msis %d (%.0f bits), B_MSIS/q %.3f"
          % (bk, .292 * bk, bh, .292 * bh, bs, .292 * bs, p["BM"] / q))
    S = Scheme(p, q, rng)
    t0, s0 = S.keygen()
    ok = worst = 0
    zs, hs, slack = [], [], 0.0
    Nk = sqrt(S.N * S.k)
    for i in range(runs):
        t, s, sp, ep = t0, s0, [[0] * S.N for _ in range(S.l)], [[0] * S.N for _ in range(S.k)]
        for _ in range(i % (depth + 1) * step):
            t, s, s2, e2 = S.rand(t, s)
            sp = [[a + b for a, b in zip(x, y)] for x, y in zip(sp, s2)]
            ep = [[a + b for a, b in zip(x, y)] for x, y in zip(ep, e2)]
        sig = S.sign(t, s, "m%d" % i)
        c, z, h = sig
        ok += S.verify(t, "m%d" % i, sig)
        nv = S.norm(z, h)
        worst = max(worst, nv / p["B2"])
        zs += [x for zi in z for x in zi]
        hs += [x for hi in h for x in hi]
        # the short vector for the base key t0, and the bound of raccoon_residual
        w = S.commit(t, sig)
        z2 = [[a - b for a, b in zip(x, y)] for x, y in zip(z, S.centre(S.mulc(c, sp), q))]
        up = [[(x << S.nw) % q for x in wi] for wi in w]
        u = S.sub(up, S.sub(S.mulA(z2), S.mulc(c, t0)))
        lhs = sqrt(l2(z2, q) ** 2 + l2(u, q) ** 2)
        rhs = nv + S.tau * l2(sp, q) + S.tau * l2(ep, q) + (S.tau * (2 ** (S.nt - 1) + q % 2 ** S.nt)
                                                            + 2 ** (S.nw - 1) + 2 * (q % 2 ** S.nw)) * Nk
        assert lhs <= rhs, (lhs, rhs)
        slack = max(slack, lhs / rhs)
    print("%d/%d signatures verify at depths 0..%d, largest norm / B2,z %.3f" % (ok, runs, depth * step, worst))
    print("residual bound held on %d/%d, largest lhs/rhs %.3f" % (runs, runs, slack))
    sz = sqrt(sum(x * x for x in zs) / len(zs))
    ez, eh = log2(sz * sqrt(2 * pi * e)), entropy(hs)
    key = (S.N * S.k * (q.bit_length() - S.nt) + 7) // 8 + 16 + 32
    sigb = 32 + (S.N * S.l * (ez + .25) + S.N * S.k * (eh + .25)) / 8
    print("z: deviation 2^%.2f, %.2f bits each. h: range %d..%d, %.2f bits each" % (log2(sz), ez, min(hs), max(hs), eh))
    print("on chain: key %d + signature %.0f = %.0f bytes (estimate.py: %d + %d)" % (key, sigb, key + sigb, p["key"], p["sig"]))
