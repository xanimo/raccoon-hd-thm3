#!/usr/bin/env python3
# Differential fuzz of verify.cpp against a verifier from bytes written on toy.py.
#
#   RG_SET=tpow2 python3 fuzz.py vectors n seed out.txt && ./verify out.txt
#
# vectors comes from `sign vec`. Each line is mutated n times and written with this
# file's verdict, which verify.cpp then has to match.
import hashlib
import os
import random
import sys
from collections import Counter
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import toy  # noqa: E402

p, q, SIGLEN = toy.pick()
S = toy.Scheme(p, q, random.Random(0))
QTBITS = (S.qt - 1).bit_length()
KO = S.SEED + 32  # where the rounded key starts
KEYLEN = KO + (S.k * S.N * QTBITS + 7) // 8
FIELDS = ((S.l, S.ZK, S.ZMAX), (S.k, S.HK, S.HMAX))
A_OF = {}


def parse(raw):
    """z and h from the body of a signature, or None where the encoding is not the one form."""
    acc, n, pos, out = int.from_bytes(raw, "little"), 8 * len(raw), 0, []
    for cnt, k, top in FIELDS:
        v = []
        for _ in range(cnt * S.N):
            if pos + 1 + k > n:
                return None
            neg = (acc >> pos) & 1
            a = (acc >> (pos + 1)) & ((1 << k) - 1)
            pos += 1 + k
            hi = 0
            while True:
                if pos >= n:
                    return None
                pos += 1
                if not (acc >> (pos - 1)) & 1:
                    break
                hi += 1
                if hi > top:
                    return None
            a |= hi << k
            if neg and a == 0:
                return None
            v.append(-a if neg else a)
        out.append([v[i:i + S.N] for i in range(0, len(v), S.N)])
    if acc >> pos:
        return None
    return out


def verify(key, mu, raw):
    if len(key) != KEYLEN or len(raw) != SIGLEN or len(mu) != 32:
        return False
    acc = int.from_bytes(key[KO:], "little")
    if 8 * (KEYLEN - KO) != S.k * S.N * QTBITS:
        return False
    th = [(acc >> (QTBITS * i)) & ((1 << QTBITS) - 1) for i in range(S.k * S.N)]
    if max(th) >= S.qt:
        return False
    zh = parse(raw[32:])
    if zh is None:
        return False
    z, h = zh
    if sum(x * x for zi in z for x in zi) + 4 ** S.nw * sum(x * x for hi in h for x in hi) > S.b2sq:
        return False
    seed = key[:S.SEED]
    if seed not in A_OF:
        S.seed = seed
        A_OF[seed] = [[S.expand(i, j) for j in range(S.l)] for i in range(S.k)]
    S.A = A_OF[seed]
    t = [[x << S.nt for x in th[i:i + S.N]] for i in range(0, len(th), S.N)]
    X = S.sub(S.mulA(z), S.mulc(S.chal(raw[:32]), t))
    w = S.add(S.rsh(X, S.nw, S.qw), h, S.qw)
    return raw[:32] == hashlib.shake_256(key[S.SEED:KO] + mu + b"".join(x.to_bytes(2, "little") for wi in w for x in wi)).digest(32)


def encode(ch, z, h):
    """enc_sig without its range check, so a coefficient can be put out of range."""
    acc, n = 0, 0
    for v, k in ((z, S.ZK), (h, S.HK)):
        for vi in v:
            for x in vi:
                neg, a = (x == "-0" or x < 0), (0 if x == "-0" else abs(x))
                acc |= (1 if neg else 0) << n
                acc |= (a & ((1 << k) - 1)) << (n + 1)
                n += 1 + k
                acc |= ((1 << (a >> k)) - 1) << n
                n += (a >> k) + 1
    body = acc.to_bytes((n + 7) // 8, "little")
    return ch + body + bytes(max(0, SIGLEN - 32 - len(body)))


def flip(b, bit):
    return b[:bit // 8] + bytes([b[bit // 8] ^ (1 << (bit % 8))]) + b[bit // 8 + 1:]


def mutate(rng, key, mu, raw):
    """One mutated case and the name of its class."""
    z, h = parse(raw[32:])
    used = len(encode(raw[:32], z, h).rstrip(b"\0"))
    c = rng.randrange(20)
    if c == 0:
        return "same", key, mu, raw
    if c == 1:
        return "sig bit", key, mu, flip(raw, rng.randrange(8 * used))
    if c == 2:
        for _ in range(rng.randrange(2, 9)):
            raw = flip(raw, rng.randrange(8 * used))
        return "sig bits", key, mu, raw
    if c == 3:
        return "pad bit", key, mu, flip(raw, 8 * used + rng.randrange(8 * (SIGLEN - used)))
    if c == 4:
        return "last used byte", key, mu, flip(raw, 8 * (used - 1) + rng.randrange(8))
    if c == 5:
        o = rng.randrange(SIGLEN)
        return "sig byte", key, mu, raw[:o] + bytes([rng.randrange(256)]) + raw[o + 1:]
    if c == 6:
        d = rng.choice([-1, 1, -2, 2, -32, 32, 1 - SIGLEN, rng.randrange(-64, 65)])
        return "length", key, mu, raw[:d] if d < 0 else raw + bytes(d)
    if c == 7:
        return "digest bit", key, flip(mu, rng.randrange(256)), raw
    if c == 8:
        return "seed or id bit", flip(key, rng.randrange(384)), mu, raw
    if c == 9:
        i = rng.randrange(S.k * S.N)
        return "key low bit", flip(key, 8 * KO + QTBITS * i), mu, raw
    if c == 10:
        return "key bit", flip(key, 8 * KO + rng.randrange(8 * (KEYLEN - KO))), mu, raw
    if c == 11:
        # a rounded key coefficient at or above qt
        i, v = rng.randrange(S.k * S.N), rng.randrange(S.qt, 1 << QTBITS) if S.qt < 1 << QTBITS else 0
        acc = int.from_bytes(key[KO:], "little")
        acc = acc & ~(((1 << QTBITS) - 1) << (QTBITS * i)) | v << (QTBITS * i)
        return "key out of range", key[:KO] + acc.to_bytes(KEYLEN - KO, "little"), mu, raw
    if c == 12:
        return "key length", key[:-1] if rng.randrange(2) else key + b"\0", mu, raw
    v, k, top = (z, S.ZK, S.ZMAX) if rng.randrange(2) else (h, S.HK, S.HMAX)
    i, j = rng.randrange(len(v)), rng.randrange(S.N)
    if c == 13:
        v[i][j] += rng.choice([-1, 1])
        return "coefficient by one", key, mu, encode(raw[:32], z, h)
    if c == 14:
        v[i][j] = -v[i][j] if v[i][j] else "-0"
        return "sign", key, mu, encode(raw[:32], z, h)
    if c == 15:
        zeros = [(a, b) for a in range(len(v)) for b in range(S.N) if v[a][b] == 0]
        if not zeros:
            return "same", key, mu, raw
        a, b = rng.choice(zeros)
        v[a][b] = "-0"
        return "negative zero", key, mu, encode(raw[:32], z, h)
    if c == 16:
        # the unary part at its limit and one past it
        s = rng.choice([-1, 1])
        v[i][j] = s * ((top + rng.randrange(2) << k) | rng.randrange(1 << k))
        return "unary limit", key, mu, encode(raw[:32], z, h)[:SIGLEN]
    if c == 17:
        z[i % S.l][j] += rng.choice([-1, 1]) * q
        out = encode(raw[:32], z, h)
        return "z plus q", key, mu, out[:SIGLEN] if len(out) > SIGLEN else out
    if c == 18:
        a, b = rng.randrange(len(v)), rng.randrange(S.N)
        v[i][j], v[a][b] = v[a][b], v[i][j]
        return "swap", key, mu, encode(raw[:32], z, h)
    o = 256 + rng.randrange(8 * (used - 32))
    return "sig and digest", key, flip(mu, rng.randrange(256)), flip(raw, o)


def work(arg):
    line, n, seed = arg
    key, mu, raw, _ = line.split()
    key, mu, raw = bytes.fromhex(key), bytes.fromhex(mu), bytes.fromhex(raw)
    rng, out = random.Random(seed), []
    for _ in range(n):
        name, k2, m2, r2 = mutate(rng, key, mu, raw)
        out.append((name, k2.hex(), m2.hex(), r2.hex(), int(verify(k2, m2, r2))))
    return out


if __name__ == "__main__":
    lines = [ln for ln in open(sys.argv[1]) if ln.strip()]
    n, seed = int(sys.argv[2]), int(sys.argv[3])
    tally = Counter()
    with Pool() as pool, open(sys.argv[4], "w") as f:
        for out in pool.imap(work, [(ln, n, seed * 100003 + i) for i, ln in enumerate(lines)]):
            for name, k2, m2, r2, v in out:
                tally[(name, v)] += 1
                f.write("%s %s %s %d\n" % (k2, m2, r2, v))
    for name in sorted(set(nm for nm, _ in tally)):
        print("%-18s accepted %5d rejected %5d" % (name, tally[(name, 1)], tally[(name, 0)]))
    print("%d cases, %d accepted" % (sum(tally.values()), sum(c for (_, v), c in tally.items() if v)))
