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
from estimate import derive, security, tail_factor  # noqa: E402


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
        self.seed = bytes(rng.randrange(256) for _ in range(self.SEED))
        self.A = [[self.expand(i, j) for j in range(self.l)] for i in range(self.k)]

    def expand(self, i, j):
        """A[i][j] in the NTT domain: 4 bytes at a time from SHAKE256(seed, i, j), masked to
        the bits of q and kept if below q."""
        need, out, n = self.N, [], 0
        mask = (1 << self.q.bit_length()) - 1
        while len(out) < need:
            n += 4 * need
            buf = hashlib.shake_256(self.seed + bytes([i, j])).digest(n)
            out = []
            for o in range(0, n, 4):
                v = int.from_bytes(buf[o:o + 4], "little") & mask
                if v < self.q:
                    out.append(v)
        return out[:need]

    def tr(self, t):
        """The identifier of a full key."""
        return hashlib.shake_256(self.seed + b"".join(x.to_bytes(4, "little") for ti in t for x in ti)).digest(32)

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

    def chash(self, t, mu, w):
        return hashlib.shake_256(self.tr(t) + mu + b"".join(x.to_bytes(2, "little") for wi in w for x in wi)).digest(32)

    def chal(self, ch):
        """tau coefficients of +-1 from a challenge hash, placed as ML-DSA's SampleInBall does."""
        # the stream has no end: a longer digest starts with the shorter one
        size = self.SIGNB + 8 * self.tau
        buf = hashlib.shake_256(ch).digest(size)
        signs, pos = int.from_bytes(buf[:self.SIGNB], "little"), self.SIGNB
        c = [0] * self.N
        for i in range(self.N - self.tau, self.N):
            while True:
                if pos == size:
                    size *= 2
                    buf = hashlib.shake_256(ch).digest(size)
                if buf[pos] <= i:
                    break
                pos += 1
            j = buf[pos]
            pos += 1
            c[i] = c[j]
            c[j] = -1 if signs & 1 else 1
            signs >>= 1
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
        ch = self.chash(t, mu, w)
        c = self.chal(ch)
        z = [[a + b for a, b in zip(x, y)] for x, y in zip(self.centre(self.mulc(c, s), self.q), r)]
        y = self.rsh(self.X(t, c, z), self.nw, self.qw)
        return ch, z, self.centre(self.sub(w, y, self.qw), self.qw)

    def norm(self, z, h):
        return sqrt(sum(x * x for zi in self.centre(z, self.q) for x in zi)
                    + 4 ** self.nw * sum(x * x for hi in h for x in hi))

    def commit(self, t, sig):
        ch, z, h = sig
        return self.add(self.rsh(self.X(t, self.chal(ch), z), self.nw, self.qw), h, self.qw)

    def verify(self, t, mu, sig):
        return sig[0] == self.chash(t, mu, self.commit(t, sig)) and self.norm(sig[1], sig[2]) ** 2 <= self.b2sq

    # ---- bytes

    ZK, HK, ZMAX, HMAX = 20, 1, 15, 31
    # bytes of the seed of A and of the sign field of a challenge: tpow2 has 32 and 8
    SEED, SIGNB = 16, 4

    @property
    def b2sq(self):
        return int(self.p["B2"]) ** 2

    def enc_key(self, t):
        """seed, identifier of the full key, and the rounded key at qt bits a coefficient."""
        bits, acc, n = (self.qt - 1).bit_length(), 0, 0
        for ti in self.rsh(t, self.nt, self.qt):
            for x in ti:
                acc |= x << n
                n += bits
        return self.seed + self.tr(t) + acc.to_bytes((n + 7) // 8, "little")

    def enc_sig(self, sig, size=None):
        """challenge hash, then each coefficient of z and of h as a sign bit, k low bits and
        the rest in unary, zero padded to a fixed size. None if it does not fit."""
        ch, z, h = sig
        acc, n = 0, 0
        for v, k, top in ((z, self.ZK, self.ZMAX), (h, self.HK, self.HMAX)):
            for vi in v:
                for x in vi:
                    a = abs(x)
                    if (a >> k) > top:
                        return None
                    acc |= (1 if x < 0 else 0) << n
                    acc |= (a & ((1 << k) - 1)) << (n + 1)
                    n += 1 + k
                    acc |= ((1 << (a >> k)) - 1) << n
                    n += (a >> k) + 1
        body = acc.to_bytes((n + 7) // 8, "little")
        if size is None:
            return ch + body
        if 32 + len(body) > size:
            return None
        return ch + body + bytes(size - 32 - len(body))


def l2(v, m):
    return sqrt(sum((((x + m // 2) % m) - m // 2) ** 2 for vi in v for x in vi))


def entropy(xs):
    n, c = len(xs), {}
    for x in xs:
        c[x] = c.get(x, 0) + 1
    return -sum(v / n * log2(v / n) for v in c.values())


SIGLEN = 3600


# Sigop weight by the rule of DIP-12: verification costs what ML-DSA-87 costs, see the readme.
WEIGHT = 8


def pick():
    """The candidate of RG_SET: table 2's verifier bound by default, or `tight` for 1.15 times
    the root mean square honest norm. Returns the parameters, q and the padded signature size."""
    if os.environ.get("RG_SET") == "tight":
        q = find_q(29, 20)
        Scheme.HK = int(os.environ.get("RG_HK", "0"))
        f = float(os.environ.get("RG_TIGHT", "1.15"))
        return derive(256, 5, 4, 29, 17, 20, 2 ** 20, 1000, q=q, tight=f), q, int(os.environ.get("RG_SIGLEN", "3480"))
    if os.environ.get("RG_SET") == "margin":
        # table 2's bound again, with the hint estimate ten blocks up for the estimator's bdd attack
        q = find_q(29, 18)
        Scheme.HK = int(os.environ.get("RG_HK", "2"))
        return derive(256, 5, 4, 29, 15, 18, 2 ** 20, 1000, q=q), q, int(os.environ.get("RG_SIGLEN", "3752"))
    if os.environ.get("RG_SET") == "pow2":
        # the margin set with sigma_t^2 = 2^12 and sigma_w^2 = 2^41, the widths ctgauss samples
        q = find_q(29, 18)
        Scheme.HK = int(os.environ.get("RG_HK", "2"))
        return (derive(256, 5, 4, 29, 15, 18, 2 ** 20, 1000, q=q, sigma_t=64.0, sigma_w=2 ** 20.5), q,
                int(os.environ.get("RG_SIGLEN", "3768")))
    if os.environ.get("RG_SET") == "tpow2":
        # the tight bound on ctgauss's widths, with nu_w 19 to keep msis at 128 bits, and the
        # challenge weight, sign field and seed length of ML-DSA-44
        q = find_q(29, 19)
        Scheme.HK = int(os.environ.get("RG_HK", "1"))
        Scheme.SEED, Scheme.SIGNB = 32, 8
        f = float(os.environ.get("RG_TIGHT", "1.26"))
        return (derive(256, 5, 4, 29, 16, 19, 2 ** 20, 1000, q=q, sigma_t=64.0, sigma_w=2 ** 20.5, tight=f, tau=39,
                       seed=32), q,
                int(os.environ.get("RG_SIGLEN", "3656")))
    if os.environ.get("RG_SET") == "tq30":
        # tpow2 with q near 2^30, nu_t 18 and nu_w 20. not the working set: see the readme
        q = find_q(30, 20)
        Scheme.HK = int(os.environ.get("RG_HK", "1"))
        f = float(os.environ.get("RG_TIGHT", "1.40"))
        return (derive(256, 5, 4, 30, 18, 20, 2 ** 20, 1000, q=q, sigma_t=64.0, sigma_w=2 ** 20.5, tight=f), q,
                int(os.environ.get("RG_SIGLEN", "3576")))
    if os.environ.get("RG_SET") == "tm8":
        # k 6 with sigma_t^2 = 2^14 and sigma_w^2 = 2^41, for margin on msis
        q = find_q(29, 20)
        Scheme.HK = int(os.environ.get("RG_HK", "1"))
        f = float(os.environ.get("RG_TIGHT", "1.26"))
        return (derive(256, 6, 4, 29, 17, 20, 2 ** 20, 1000, q=q, sigma_t=128.0, sigma_w=2 ** 20.5, tight=f), q,
                int(os.environ.get("RG_SIGLEN", "3656")))
    q = find_q(30, 19)
    return derive(256, 5, 4, 30, 16, 19, 2 ** 20, 1000, q=q), q, 3600


def emit(S, rng, n, hpath, vpath):
    """Write the constants a verifier needs and test vectors: key, digest, signature, verdict."""
    q, R = S.q, S.R
    keylen = len(S.enc_key([[0] * S.N] * S.k))
    with open(hpath, "w") as f:
        for name, v in (("N", S.N), ("K", S.k), ("L", S.l), ("Q", q), ("QBITS", q.bit_length()), ("PSI", R.psi),
                        ("IPSI", pow(R.psi, q - 2, q)), ("NINV", pow(S.N, q - 2, q)), ("NU_T", S.nt),
                        ("NU_W", S.nw), ("TAU", S.tau), ("QT", S.qt), ("QW", S.qw), ("QTBITS", (S.qt - 1).bit_length()),
                        ("B2SQ", S.b2sq), ("ZK", S.ZK), ("HK", S.HK), ("ZMAX", S.ZMAX), ("HMAX", S.HMAX),
                        ("SEEDLEN", S.SEED), ("SIGNB", S.SIGNB), ("KEYLEN", keylen), ("SIGLEN", SIGLEN), ("WEIGHT", WEIGHT)):
            f.write("#define RG_%s %dULL\n" % (name, v))
        lg = [2 * log2(S.p[nm]) for nm in ("sigma_t", "sigma_w")]
        if all(abs(x - round(x)) < 1e-9 for x in lg):  # log2 of sigma^2, when both are integers
            f.write("#define RG_LGS2T %dU\n#define RG_LGS2W %dU\n" % (round(lg[0]), round(lg[1])))
            # the squared norm a derivation tweak may have, see ckd.md
            st = S.p["sigma_t"]
            f.write("#define RG_BS2 %dULL\n#define RG_BE2 %dULL\n"
                    % tuple(int((tail_factor(S.N * d, st) * st) ** 2 * S.N * d) for d in (S.l, S.k)))
    t0, s0 = S.keygen()
    out = []
    for i in range(n):
        t, s = t0, s0
        for _ in range(i % 4):
            t, s, _, _ = S.rand(t, s)
        mu = hashlib.sha256(b"vector %d" % i).digest()
        sig = S.sign(t, s, mu)
        assert S.verify(t, mu, sig)
        key, raw = S.enc_key(t), S.enc_sig(sig, SIGLEN)
        out.append((key, mu, raw, 1))
        flip = lambda b, bit: b[:bit // 8] + bytes([b[bit // 8] ^ (1 << (bit % 8))]) + b[bit // 8 + 1:]
        used = len(S.enc_sig(sig))
        out.append((key, mu, flip(raw, rng.randrange(256)), 0))                    # challenge hash
        out.append((key, mu, flip(raw, 256 + rng.randrange(8 * (used - 33))), 0))  # z or h
        out.append((key, mu, flip(raw, 8 * SIGLEN - 1 - rng.randrange(64)), 0))    # padding
        out.append((key, flip(mu, rng.randrange(256)), raw, 0))                    # digest
        out.append((flip(key, rng.randrange(8 * S.SEED)), mu, raw, 0))             # seed of A
        out.append((flip(key, 8 * S.SEED + rng.randrange(256)), mu, raw, 0))       # identifier
        out.append((key, mu, raw[:-1], 0))                                         # short
        out.append((key, mu, raw + b"\0", 0))                                      # long
    with open(vpath, "w") as f:
        for key, mu, raw, v in out:
            f.write("%s %s %s %d\n" % (key.hex(), mu.hex(), raw.hex(), v))
    print("wrote %s and %d vectors to %s" % (hpath, len(out), vpath))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "emit":
        rng = random.Random(2)
        p, q, SIGLEN = pick()
        S = Scheme(p, q, rng)
        emit(S, rng, int(sys.argv[2]), sys.argv[3], sys.argv[4])
        sys.exit(0)
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(1)
    p, q, SIGLEN = pick()
    print("q = %d, prime, q mod 512 = %d, q mod 2^nu_w = %d" % (q, q % 512, q % 2 ** p["nu_w"]))
    bk, bh, bs = security(p)
    print("mlwe key %d (%.0f bits), mlwe with hints %d (%.0f bits), msis %d (%.0f bits), B_MSIS/q %.3f"
          % (bk, .292 * bk, bh, .292 * bh, bs, .292 * bs, p["BM"] / q))
    S = Scheme(p, q, rng)
    t0, s0 = S.keygen()
    ok = worst = 0
    zs, hs, slack, lens, nvs = [], [], 0.0, [], []
    Nk = sqrt(S.N * S.k)
    for i in range(runs):
        t, s, sp, ep = t0, s0, [[0] * S.N for _ in range(S.l)], [[0] * S.N for _ in range(S.k)]
        for _ in range(i % (depth + 1) * step):
            t, s, s2, e2 = S.rand(t, s)
            sp = [[a + b for a, b in zip(x, y)] for x, y in zip(sp, s2)]
            ep = [[a + b for a, b in zip(x, y)] for x, y in zip(ep, e2)]
        mu = hashlib.sha256(b"m%d" % i).digest()
        sig = S.sign(t, s, mu)
        ch, z, h = sig
        c = S.chal(ch)
        ok += S.verify(t, mu, sig)
        lens.append(len(S.enc_sig(sig)))
        nv = S.norm(z, h)
        worst = max(worst, nv / p["B2"])
        nvs.append(nv / p["B2"])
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
    key = (S.N * S.k * (q.bit_length() - S.nt) + 7) // 8 + S.SEED + 32
    sigb = 32 + (S.N * S.l * (ez + .25) + S.N * S.k * (eh + .25)) / 8
    print("z: deviation 2^%.2f, %.2f bits each. h: range %d..%d, %.2f bits each" % (log2(sz), ez, min(hs), max(hs), eh))
    print("entropy: key %d + signature %.0f = %.0f bytes (estimate.py: %d + %d)" % (key, sigb, key + sigb, p["key"], p["sig"]))
    ml, sd = sum(lens) / len(lens), sqrt(sum(x * x for x in lens) / len(lens) - (sum(lens) / len(lens)) ** 2)
    print("encoded: key %d, signature %.0f bytes mean, %d to %d, deviation %.1f" % (len(S.enc_key(t0)), ml, min(lens), max(lens), sd))
    nm = sum(nvs) / len(nvs)
    nsd = sqrt(sum((x - nm) ** 2 for x in nvs) / len(nvs))
    print("norm / B2,z: mean %.4f, deviation %.4f, the bound is %.1f deviations above the mean" % (nm, nsd, (1 - nm) / nsd))
    print("padded to %d: %d of %d fit" % (SIGLEN, sum(x <= SIGLEN for x in lens), len(lens)))
