#!/usr/bin/env python3
# Derivation by path for the toy Raccoon-G, as ckd.md has it, written apart from sign.cpp:
# the hashing and the arithmetic are toy.py's and only the sampler is shared, through
# ctgauss as a shared library.
#
#   cc -O2 -shared -fPIC -o libctgauss.so ctgauss/ctgauss.c
#   RG_SET=tpow2 python3 ckd.py side vectors [pub]
#
# side and vectors come from `sign hd`, pub from `sign pub`. Checks that the account key from
# the master seed is the one in side, that each child key from the extended public key alone is
# the key in vectors and in pub, and that each signature verifies under it.
import ctypes
import hashlib
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import toy  # noqa: E402
from estimate import tail_factor  # noqa: E402

p, q, toy.SIGLEN = toy.pick()
S = toy.Scheme(p, q, random.Random(0))

lib = ctypes.CDLL(os.environ.get("CTGAUSS", "./libctgauss.so"))
lib.ctgauss_pair.argtypes = [ctypes.c_uint64 * 2, ctypes.c_uint64 * 2, ctypes.c_uint, ctypes.c_int64 * 2]
LG = round(2 * toy.log2(p["sigma_t"]))
BS2, BE2 = (int((tail_factor(S.N * d, p["sigma_t"]) * p["sigma_t"]) ** 2 * S.N * d) for d in (S.l, S.k))
BS2, BE2 = int(os.environ.get("RG_BS2", BS2)), int(os.environ.get("RG_BE2", BE2))  # to test the counter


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


def shake(n, *parts):
    return hashlib.shake_256(b"".join(parts)).digest(n)


def le32(v):
    return v.to_bytes(4, "little")


class Stream:
    def __init__(self, data):
        self.data, self.buf, self.pos = data, b"", 0

    def read(self, n):
        if self.pos + n > len(self.buf):
            self.buf = hashlib.shake_256(self.data).digest(2 * (self.pos + n) + 65536)
        self.pos += n
        return self.buf[self.pos - n:self.pos]


def gauss_t(g):
    """One polynomial of rounded gaussians of width sigma_t, 32 bytes of the stream an attempt."""
    out = []
    while len(out) < S.N:
        b = g.read(32)
        a = [int.from_bytes(b[8 * i:8 * i + 8], "little") for i in range(4)]
        v = (ctypes.c_int64 * 2)()
        if lib.ctgauss_pair((ctypes.c_uint64 * 2)(*a[:2]), (ctypes.c_uint64 * 2)(*a[2:]), LG, v):
            out += [v[0], v[1]]
    return out


def sample(g):
    return [gauss_t(g) for _ in range(S.l)], [gauss_t(g) for _ in range(S.k)]


def set_seed(seedA):
    if S.seed != seedA:
        S.seed = seedA
        S.A = [[S.expand(i, j) for j in range(S.l)] for i in range(S.k)]


def keygen(seedA, kseed):
    set_seed(seedA)
    s, e = sample(Stream(kseed + b"\0"))
    return [[x % S.q for x in ti] for ti in S.add(S.mulA(s), e)], s


def master(seed):
    o = shake(80, seed, b"\x10")
    return o[:16], o[16:48], o[48:]


def harden(node, i):
    o = shake(64, node[1], node[2], le32(i), b"\x11")
    return node[0], o[:32], o[32:]


def tweak(cc, tr, path):
    ctr = 0
    while True:
        rho = shake(32, cc, tr, bytes([len(path)]), b"".join(map(le32, path)), le32(ctr), b"\x12")
        s2, e2 = sample(Stream(rho + b"\x01"))
        if sum(x * x for v in s2 for x in v) <= BS2 and sum(x * x for v in e2 for x in v) <= BE2:
            return s2, e2
        ctr += 1


def ckd_pub(seedA, cc, t, path):
    set_seed(seedA)
    s2, e2 = tweak(cc, S.tr(t), path)
    return S.add(S.add(t, S.mulA(s2)), e2)


def ckd_priv(seedA, cc, t, s, path):
    set_seed(seedA)
    s2, _ = tweak(cc, S.tr(t), path)
    return [[a + b for a, b in zip(x, y)] for x, y in zip(s, s2)]


def enc_xpub(seedA, cc, t):
    bits, acc, n = S.q.bit_length(), 0, 0
    for ti in t:
        for x in ti:
            acc |= x << n
            n += bits
    return seedA + cc + acc.to_bytes((n + 7) // 8, "little")


def dec_xpub(b):
    bits, acc = S.q.bit_length(), int.from_bytes(b[48:], "little")
    t = [[(acc >> (bits * (i * S.N + j))) & ((1 << bits) - 1) for j in range(S.N)] for i in range(S.k)]
    assert all(x < S.q for ti in t for x in ti) and acc >> (bits * S.N * S.k) == 0
    assert len(b) == 48 + (bits * S.N * S.k + 7) // 8
    return b[:16], b[16:48], t


if __name__ == "__main__":
    side = open(sys.argv[1]).read().split("\n")
    seed, xpub = (bytes.fromhex(x) for x in side[0].split())
    node = master(seed)
    for i in (44, 3, 0):
        node = harden(node, i)
    t0, s0 = keygen(node[0], node[1])
    print("account key from the master seed is the one in side: %s" % (enc_xpub(node[0], node[2], t0) == xpub))
    seedA, cc, t = dec_xpub(xpub)
    pub = open(sys.argv[3]).read().split() if len(sys.argv) > 3 else None
    okk = oks = okp = okz = n = 0
    rng = random.Random(7)
    for i, (lv, lp) in enumerate(zip(open(sys.argv[2]), side[1:])):
        key, mu, raw, _ = lv.split()
        path = [int(x) for x in lp.split()[1:]]
        tc = ckd_pub(seedA, cc, t, path)
        okk += S.enc_key(tc).hex() == key
        okp += pub is None or pub[i] == key
        oks += S.verify(tc, bytes.fromhex(mu), decode(bytes.fromhex(raw)))
        # the secret from the private side is the secret of the key from the public side
        sc = ckd_priv(seedA, cc, t0, s0, path)
        d = S.centre(S.sub(tc, S.mulA(sc)), S.q)
        # and a signature made with it here verifies under that key
        S.rng = rng
        m2 = hashlib.sha256(b"ckd %d" % i).digest()
        okz += sum(x * x for v in d for x in v) <= 4 * BE2 and S.verify(tc, m2, S.sign(tc, sc, m2))
        n += 1
    print("%d paths: %d keys match vectors, %d match pub, %d signatures verify, %d secrets fit their key and sign"
          % (n, okk, okp, oks, okz))
    sys.exit(not (okk == okp == oks == okz == n and enc_xpub(node[0], node[2], t0) == xpub))
