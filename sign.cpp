// A signer for the toy Raccoon-G of toy.py: keygen from a seed, the additive tweak of RandPK
// and sign, in integers only, with gaussians from cdt.h. Secret values meet no branch, no table
// index and no division. Constants come from params.h. Not reviewed, and the scheme is not a
// standard.
//
//   python3 cdt.py > cdt.h && g++ -O2 -o sign sign.cpp
//   ./sign vec 200 3 1 out.txt full.txt && ./verify out.txt
//   ./sign hd 60 out.txt side.txt && ./verify out.txt && ./sign pub side.txt
//   ./sign one "a seed string" [mu as 64 hex digits]
//
// What is treated as public: the seed of A, the key t, the rounded commitment w and the
// challenge of every attempt, whether an attempt passed the norm and size checks, and z and h
// of the attempt that passed.
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <cmath>
#include <algorithm>
#include <vector>

#ifndef RG_PARAMS
#define RG_PARAMS "params.h"
#endif
#include RG_PARAMS
#ifndef RG_SEEDLEN
#define RG_SEEDLEN 16ULL // bytes of the seed of A
#endif
#ifndef RG_SIGNB
#define RG_SIGNB 4ULL // bytes of the sign field of a challenge
#endif
#ifdef RG_LGS2T
#include "ctgauss/ctgauss.h"
#else
#include "cdt.h"
#endif

#ifdef CTGRIND
#include <valgrind/memcheck.h>
#define SECRET(p, n) VALGRIND_MAKE_MEM_UNDEFINED(p, n)
#define PUBLIC(p, n) VALGRIND_MAKE_MEM_DEFINED(p, n)
#else
#define SECRET(p, n)
#define PUBLIC(p, n)
#endif

typedef uint64_t u64;
typedef int64_t i64;
typedef unsigned __int128 u128;
static const u64 Q = RG_Q;
static const int N = RG_N, K = RG_K, L = RG_L;

// ---- SHAKE256, as in verify.cpp

static const u64 RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL};
static inline u64 rotl(u64 x, int n) { return (x << n) | (x >> (64 - n)); }

static void keccakf(u64 s[25])
{
    static const int R[24] = {1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44};
    static const int P[24] = {10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1};
    u64 c[5], t;
    for (int r = 0; r < 24; r++) {
        for (int i = 0; i < 5; i++) c[i] = s[i] ^ s[i + 5] ^ s[i + 10] ^ s[i + 15] ^ s[i + 20];
        for (int i = 0; i < 5; i++) {
            t = c[(i + 4) % 5] ^ rotl(c[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) s[j + i] ^= t;
        }
        t = s[1];
        for (int i = 0; i < 24; i++) {
            u64 x = s[P[i]];
            s[P[i]] = rotl(t, R[i]);
            t = x;
        }
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; i++) c[i] = s[j + i];
            for (int i = 0; i < 5; i++) s[j + i] ^= ~c[(i + 1) % 5] & c[(i + 2) % 5];
        }
        s[0] ^= RC[r];
    }
}

struct Shake256 {
    u64 s[25];
    unsigned char buf[136];
    size_t pos;
    bool squeezing;
    Shake256() : pos(0), squeezing(false) { memset(s, 0, sizeof(s)); }
    void block()
    {
        for (int i = 0; i < 17; i++) {
            u64 v = 0;
            for (int j = 0; j < 8; j++) v |= (u64)buf[8 * i + j] << (8 * j);
            s[i] ^= v;
        }
        keccakf(s);
    }
    void absorb(const unsigned char* in, size_t n)
    {
        for (size_t i = 0; i < n; i++) {
            buf[pos++] = in[i];
            if (pos == 136) { block(); pos = 0; }
        }
    }
    void squeeze(unsigned char* out, size_t n)
    {
        if (!squeezing) {
            memset(buf + pos, 0, 136 - pos);
            buf[pos] ^= 0x1f;
            buf[135] ^= 0x80;
            block();
            pos = 0;
            squeezing = true;
        }
        for (size_t i = 0; i < n; i++) {
            if (pos == 136) { keccakf(s); pos = 0; }
            out[i] = (unsigned char)(s[pos / 8] >> (8 * (pos % 8)));
            pos++;
        }
    }
};

// ---- arithmetic mod Q without branches or division

static const u64 BM = (u64)(((u128)1 << 64) / RG_Q); // a constant, folded when compiled

// all ones if x < 0
static inline u64 neg(i64 x) { return (u64)(x >> 63); }
// x - m if x >= m, for x < 2m
static inline u64 csub(u64 x, u64 m)
{
    u64 t = x - m;
    return t + (m & neg((i64)t));
}
// u mod Q for any u
static inline u64 barrett(u64 u)
{
    u64 qh = (u64)(((u128)u * BM) >> 64);
    return csub(u - qh * Q, Q);
}
static inline u64 mulmod(u64 a, u64 b) { return barrett(a * b); }
// x mod Q for |x| < 2^61
static inline u64 red(i64 x) { return barrett((u64)(x + (i64)(Q << 32))); }
static inline u64 addmod(u64 a, u64 b) { return csub(a + b, Q); }
static inline u64 submod(u64 a, u64 b)
{
    u64 t = a - b;
    return t + (Q & neg((i64)t));
}
// x in [0, m) to (-m/2, m/2], m odd
static inline i64 centre(u64 x, u64 m)
{
    return (i64)x - (i64)(m & neg((i64)((m - 1) / 2 - x)));
}
// ((x + 2^(nu-1)) >> nu) mod qn, for x < Q
static inline u64 rsh(u64 x, int nu, u64 qn) { return csub((x + (1ULL << (nu - 1))) >> nu, qn); }

// tables of public constants, built once with ordinary arithmetic
static u64 powm(u64 b, u64 e)
{
    u64 r = 1;
    for (b %= Q; e; e >>= 1, b = b * b % Q)
        if (e & 1) r = r * b % Q;
    return r;
}
static u64 TW[RG_N], ITW[RG_N], ZF[RG_N], ZI[RG_N];
static int BR[RG_N];
static void tables()
{
    u64 ipsi = RG_IPSI, w = RG_PSI * RG_PSI % Q, iw = ipsi * ipsi % Q;
    for (int i = 0; i < N; i++) {
        TW[i] = powm(RG_PSI, i);
        ITW[i] = powm(ipsi, i) * RG_NINV % Q;
        int r = 0;
        for (int b = 0; (1 << b) < N; b++) r |= ((i >> b) & 1) << (7 - b);
        BR[i] = r;
    }
    int o = 0;
    for (int len = 2; len <= N; len <<= 1) {
        u64 wl = powm(w, N / len), iwl = powm(iw, N / len), x = 1, y = 1;
        for (int k = 0; k < len / 2; k++, o++) {
            ZF[o] = x;
            ZI[o] = y;
            x = x * wl % Q;
            y = y * iwl % Q;
        }
    }
}

static void fft(u64* a, const u64* z)
{
    for (int i = 0; i < N; i++)
        if (i < BR[i]) { u64 t = a[i]; a[i] = a[BR[i]]; a[BR[i]] = t; }
    int o = 0;
    for (int len = 2; len <= N; o += len / 2, len <<= 1)
        for (int i = 0; i < N; i += len)
            for (int k = 0; k < len / 2; k++) {
                u64 u = a[i + k], v = mulmod(a[i + k + len / 2], z[o + k]);
                a[i + k] = addmod(u, v);
                a[i + k + len / 2] = submod(u, v);
            }
}
static void ntt(u64* a)
{
    for (int i = 0; i < N; i++) a[i] = mulmod(a[i], TW[i]);
    fft(a, ZF);
}
static void intt(u64* a)
{
    fft(a, ZI);
    for (int i = 0; i < N; i++) a[i] = mulmod(a[i], ITW[i]);
}

// ---- gaussians

#ifdef RG_LGS2T
// Rounded gaussians of variance 2^lg from ctgauss, 32 bytes of the stream an attempt. Whether
// an attempt is accepted is public, as in ctgauss_from_stream.
static void gauss_ct(Shake256& g, i64* out, unsigned int lg)
{
    for (int i = 0; i < N; i += 2) {
        for (;;) {
            unsigned char b[32];
            uint64_t a[4] = {0, 0, 0, 0};
            int64_t v[2];
            g.squeeze(b, 32);
            for (int j = 0; j < 32; j++) a[j >> 3] |= (uint64_t)b[j] << (8 * (j & 7));
            int ok = ctgauss_pair(a, a + 2, lg, v);
            PUBLIC(&ok, sizeof(ok));
            if (!ok) continue;
            out[i] = v[0];
            out[i + 1] = v[1];
            break;
        }
    }
}
static void gauss_t(Shake256& g, i64* out) { gauss_ct(g, out, RG_LGS2T); }
static void gauss_w(Shake256& g, i64* out) { gauss_ct(g, out, RG_LGS2W); }
#else
// 1 if a < b
static inline u64 lt64(u64 a, u64 b) { return ((~a & b) | ((~a | b) & (a - b))) >> 63; }

// One base sample: the count of table entries that a uniform 128-bit u is at or above, over
// the whole table, with a uniform sign.
static i64 base(Shake256& g, const unsigned long long (*T)[2], int n)
{
    unsigned char b[17];
    g.squeeze(b, 17);
    u64 lo = 0, hi = 0;
    for (int i = 0; i < 8; i++) {
        lo |= (u64)b[i] << (8 * i);
        hi |= (u64)b[8 + i] << (8 * i);
    }
    u64 x = 0;
    for (int i = 0; i < n; i++) {
        u64 bl = lt64(lo, T[i][1]), t = hi - T[i][0];
        x += 1 ^ (lt64(hi, T[i][0]) | lt64(t, bl));
    }
    u64 m = (u64)0 - (b[16] & 1);
    return (i64)((x ^ m) - m);
}
static void gauss_t(Shake256& g, i64* out)
{
    for (int i = 0; i < N; i++) out[i] = base(g, CDT_T, CDT_T_N);
}
static void gauss_w(Shake256& g, i64* out)
{
    for (int i = 0; i < N; i++) {
        i64 z = base(g, CDT_W, CDT_W_N);
        for (int j = 0; j < CHAIN_N; j++) z = CHAIN_K[j] * z + base(g, CDT_W, CDT_W_N);
        out[i] = z;
    }
}
#endif

// ---- keys

struct Key {
    unsigned char seed[RG_SEEDLEN], tr[32];
    u64 A[RG_K][RG_L][RG_N]; // in the transform domain
    u64 t[RG_K][RG_N];
    i64 s[RG_L][RG_N];
};

static void expandA(const unsigned char* seed, int i, int j, u64* out)
{
    Shake256 h;
    unsigned char ij[2] = {(unsigned char)i, (unsigned char)j};
    h.absorb(seed, RG_SEEDLEN);
    h.absorb(ij, 2);
    const u64 mask = (1ULL << RG_QBITS) - 1;
    for (int n = 0; n < N;) {
        unsigned char b[4];
        h.squeeze(b, 4);
        u64 v = ((u64)b[0] | (u64)b[1] << 8 | (u64)b[2] << 16 | (u64)b[3] << 24) & mask;
        if (v < Q) out[n++] = v;
    }
}

// out = A v
static void mulA(const Key& k, const i64 v[RG_L][RG_N], u64 out[RG_K][RG_N])
{
    static u64 vh[RG_L][RG_N];
    for (int j = 0; j < L; j++) {
        for (int n = 0; n < N; n++) vh[j][n] = red(v[j][n]);
        ntt(vh[j]);
    }
    for (int i = 0; i < K; i++) {
        for (int n = 0; n < N; n++) {
            u64 acc = 0;
            for (int j = 0; j < L; j++) acc += mulmod(k.A[i][j][n], vh[j][n]);
            out[i][n] = barrett(acc);
        }
        intt(out[i]);
    }
}

static void identifier(Key& k)
{
    Shake256 h;
    h.absorb(k.seed, RG_SEEDLEN);
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) {
            unsigned char b[4] = {(unsigned char)k.t[i][n], (unsigned char)(k.t[i][n] >> 8),
                                  (unsigned char)(k.t[i][n] >> 16), (unsigned char)(k.t[i][n] >> 24)};
            h.absorb(b, 4);
        }
    h.squeeze(k.tr, 32);
}

// Volatile so the store is not removed as dead.
static void wipe(void* p, size_t n)
{
    volatile unsigned char* v = (volatile unsigned char*)p;
    while (n--) *v++ = 0;
}

// t += A s2 + e2 and s += s2. Straight-line in s2 and e2.
static void add_core(Key& k, const i64 s2[RG_L][RG_N], const i64 e2[RG_K][RG_N])
{
    static u64 as[RG_K][RG_N];
    mulA(k, s2, as);
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) k.t[i][n] = addmod(k.t[i][n], addmod(as[i][n], red(e2[i][n])));
    for (int j = 0; j < L; j++)
        for (int n = 0; n < N; n++) k.s[j][n] += s2[j][n];
    wipe(as, sizeof(as));
}

// add_core with s2 and e2 from the stream g. Keygen is this from zero.
static void add_key(Key& k, Shake256& g)
{
    static i64 s2[RG_L][RG_N], e2[RG_K][RG_N];
    for (int j = 0; j < L; j++) gauss_t(g, s2[j]);
    for (int i = 0; i < K; i++) gauss_t(g, e2[i]);
    add_core(k, s2, e2);
    PUBLIC(k.t, sizeof(k.t));
    identifier(k);
    wipe(s2, sizeof(s2));
    wipe(e2, sizeof(e2));
}

/** Zeroes the secret of a key that is no longer needed. */
static void wipe_key(Key& k) { wipe(k.s, sizeof(k.s)); }

static void keygen(Key& k, const unsigned char seedA[RG_SEEDLEN], const unsigned char* seed, size_t n)
{
    memcpy(k.seed, seedA, RG_SEEDLEN);
    for (int i = 0; i < K; i++)
        for (int j = 0; j < L; j++) expandA(k.seed, i, j, k.A[i][j]);
    memset(k.t, 0, sizeof(k.t));
    memset(k.s, 0, sizeof(k.s));
    Shake256 g;
    unsigned char d = 0;
    g.absorb(seed, n);
    g.absorb(&d, 1);
    add_key(k, g);
    wipe(&g, sizeof(g));
}

static void tweak(Key& k, const unsigned char* rho, size_t n)
{
    Shake256 g;
    unsigned char d = 1;
    g.absorb(rho, n);
    g.absorb(&d, 1);
    add_key(k, g);
    wipe(&g, sizeof(g));
}

struct BitW {
    unsigned char* p;
    size_t pos;
    void bit(unsigned b) { p[pos / 8] |= (unsigned char)(b << (pos % 8)); pos++; }
    void bits(u64 v, int k) { for (int i = 0; i < k; i++) bit((v >> i) & 1); }
};

#ifdef RG_BS2
// ---- derivation, as ckd.md has it

// A seed node: the seed of A, the seed of its key and its chain code.
struct Node {
    unsigned char seedA[RG_SEEDLEN], kseed[32], cc[32];
};
// An extended key: a key, its chain code and how many tweaks it is from a seed node's key.
// With k.s zero it is an extended public key.
struct Ext {
    Key k;
    unsigned char cc[32];
    int depth;
};
#ifndef RG_HD_DEPTH
#define RG_HD_DEPTH 31
#endif
static const size_t XPUBLEN = RG_SEEDLEN + 33 + (RG_K * RG_N * RG_QBITS + 7) / 8;

static void le32(Shake256& h, uint32_t v)
{
    unsigned char b[4] = {(unsigned char)v, (unsigned char)(v >> 8), (unsigned char)(v >> 16), (unsigned char)(v >> 24)};
    h.absorb(b, 4);
}

static void master(Node& m, const unsigned char* seed, size_t n)
{
    Shake256 h;
    unsigned char d = 0x10, out[RG_SEEDLEN + 64];
    h.absorb(seed, n);
    h.absorb(&d, 1);
    h.squeeze(out, sizeof(out));
    memcpy(m.seedA, out, RG_SEEDLEN);
    memcpy(m.kseed, out + RG_SEEDLEN, 32);
    memcpy(m.cc, out + RG_SEEDLEN + 32, 32);
    wipe(out, sizeof(out));
    wipe(&h, sizeof(h));
}

// The hardened child i' of a seed node: a new key seed and chain code under the same A. The
// index is hashed with bit 31 set.
static void harden(Node& c, const Node& p, uint32_t i)
{
    Shake256 h;
    unsigned char d = 0x11, out[64];
    h.absorb(p.kseed, 32);
    h.absorb(p.cc, 32);
    le32(h, i | 0x80000000u);
    h.absorb(&d, 1);
    h.squeeze(out, 64);
    memcpy(c.seedA, p.seedA, RG_SEEDLEN);
    memcpy(c.kseed, out, 32);
    memcpy(c.cc, out + 32, 32);
    wipe(out, sizeof(out));
    wipe(&h, sizeof(h));
}

static void ext_of(Ext& x, const Node& n)
{
    keygen(x.k, n.seedA, n.kseed, 32);
    memcpy(x.cc, n.cc, 32);
    x.depth = 0;
}

// out = the hardened child i' of a node that is not a seed node, as a seed node's key: its
// key seed and chain code are hashed from the secret, the chain code and the index. out may be p.
static void harden_ext(Ext& out, const Ext& p, uint32_t i)
{
    Shake256 h;
    Node c;
    unsigned char d = 0x13, o[64];
    for (int j = 0; j < L; j++)
        for (int n = 0; n < N; n++) {
            u64 v = (u64)p.k.s[j][n];
            unsigned char b[8];
            for (int a = 0; a < 8; a++) b[a] = (unsigned char)(v >> (8 * a));
            h.absorb(b, 8);
            wipe(b, 8);
        }
    h.absorb(p.cc, 32);
    le32(h, i | 0x80000000u);
    h.absorb(&d, 1);
    h.squeeze(o, 64);
    memcpy(c.seedA, p.k.seed, RG_SEEDLEN);
    memcpy(c.kseed, o, 32);
    memcpy(c.cc, o + 32, 32);
    ext_of(out, c);
    wipe(o, sizeof(o));
    wipe(&c, sizeof(c));
    wipe(&h, sizeof(h));
}

// out = the child i of par: par plus a tweak at the first counter whose tweak is within RG_BS2
// and RG_BE2, with the chain code from the same hash. The tweak is a function of par's chain
// code, identifier and i, so nothing here is secret from a holder of par's extended public key.
// False for a hardened index or a parent at the depth cap. out may be par.
static bool child(Ext& out, const Ext& par, uint32_t idx)
{
    static i64 s2[RG_L][RG_N], e2[RG_K][RG_N];
    unsigned char I[64];
    if (idx >> 31 || par.depth >= RG_HD_DEPTH) return false;
    for (uint32_t ctr = 0;; ctr++) {
        Shake256 h, g;
        unsigned char dom = 0x12, one = 1;
        h.absorb(par.cc, 32);
        h.absorb(par.k.tr, 32);
        le32(h, idx);
        le32(h, ctr);
        h.absorb(&dom, 1);
        h.squeeze(I, 64);
        g.absorb(I, 32);
        g.absorb(&one, 1);
        u64 ns = 0, ne = 0;
        for (int j = 0; j < L; j++) {
            gauss_t(g, s2[j]);
            for (int n = 0; n < N; n++) ns += (u64)(s2[j][n] * s2[j][n]);
        }
        for (int i = 0; i < K; i++) {
            gauss_t(g, e2[i]);
            for (int n = 0; n < N; n++) ne += (u64)(e2[i][n] * e2[i][n]);
        }
        if (ns <= RG_BS2 && ne <= RG_BE2) break;
    }
    if (&out != &par) out = par;
    memcpy(out.cc, I + 32, 32);
    out.depth++;
    add_core(out.k, s2, e2);
    identifier(out.k);
    return true;
}

static void enc_xpub(const Ext& x, unsigned char* out)
{
    memset(out, 0, XPUBLEN);
    memcpy(out, x.k.seed, RG_SEEDLEN);
    memcpy(out + RG_SEEDLEN, x.cc, 32);
    out[RG_SEEDLEN + 32] = (unsigned char)x.depth;
    BitW w = {out + RG_SEEDLEN + 33, 0};
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) w.bits(x.k.t[i][n], RG_QBITS);
}

// An extended key with no secret from its encoding. False if the depth is over the cap, a
// coefficient is not below Q or the padding bits are not zero.
static bool dec_xpub(Ext& x, const unsigned char* in)
{
    Key& k = x.k;
    memcpy(k.seed, in, RG_SEEDLEN);
    memcpy(x.cc, in + RG_SEEDLEN, 32);
    x.depth = in[RG_SEEDLEN + 32];
    if (x.depth > RG_HD_DEPTH) return false;
    for (int i = 0; i < K; i++)
        for (int j = 0; j < L; j++) expandA(k.seed, i, j, k.A[i][j]);
    memset(k.s, 0, sizeof(k.s));
    size_t pos = 0;
    const unsigned char* p = in + RG_SEEDLEN + 33;
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) {
            u64 v = 0;
            for (int b = 0; b < (int)RG_QBITS; b++, pos++) v |= (u64)((p[pos / 8] >> (pos % 8)) & 1) << b;
            if (v >= Q) return false;
            k.t[i][n] = v;
        }
    for (; pos < 8 * (XPUBLEN - RG_SEEDLEN - 33); pos++)
        if ((p[pos / 8] >> (pos % 8)) & 1) return false;
    identifier(k);
    return true;
}
#endif

static void enc_key(const Key& k, unsigned char out[RG_KEYLEN])
{
    memset(out, 0, RG_KEYLEN);
    memcpy(out, k.seed, RG_SEEDLEN);
    memcpy(out + RG_SEEDLEN, k.tr, 32);
    BitW w = {out + RG_SEEDLEN + 32, 0};
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) w.bits(rsh(k.t[i][n], RG_NU_T, RG_QT), RG_QTBITS);
}

static void challenge(const unsigned char* ch, i64* c)
{
    Shake256 h;
    h.absorb(ch, 32);
    unsigned char buf[RG_SIGNB];
    h.squeeze(buf, sizeof(buf));
    u64 signs = 0;
    for (size_t b = 0; b < sizeof(buf); b++) signs |= (u64)buf[b] << (8 * b);
    memset(c, 0, N * sizeof(i64));
    for (int i = N - (int)RG_TAU; i < N; i++) {
        // the next byte of the stream that is at most i, however many it takes
        unsigned char j;
        do {
            h.squeeze(&j, 1);
        } while (j > i);
        c[i] = c[j];
        c[j] = (signs & 1) ? -1 : 1;
        signs >>= 1;
    }
}

// One coefficient's encoded bits, and whether its unary part is over the cap.
static inline void measure(i64 x, int k, u64 top, u64& bits, u64& over)
{
    u64 m = neg(x), a = ((u64)x ^ m) - m, hi = a >> k;
    bits += 2 + k + hi;
    over |= neg((i64)(top - hi));
}

// W = round(A r + e2). Straight-line in r and e2.
static void commit_core(const Key& k, const i64 r[RG_L][RG_N], const i64 e2[RG_K][RG_N], u64 W[RG_K][RG_N])
{
    mulA(k, r, W);
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) W[i][n] = rsh(addmod(W[i][n], red(e2[i][n])), RG_NU_W, RG_QW);
}

// z = c s + r and h = w - round(A z - c 2^nu_t t^), with S and C in the transform domain.
// Returns nonzero if the attempt is to be rejected. Straight-line in S and r.
static u64 respond_core(const Key& k, const u64 S[RG_L][RG_N], const i64 r[RG_L][RG_N], const u64 C[RG_N],
                        const u64 W[RG_K][RG_N], i64 z[RG_L][RG_N], i64 h[RG_K][RG_N], u64 T[RG_N], u128& norm)
{
    static u64 X[RG_K][RG_N];
    for (int j = 0; j < L; j++) {
        for (int n = 0; n < N; n++) T[n] = mulmod(C[n], S[j][n]);
        intt(T);
        for (int n = 0; n < N; n++) z[j][n] = centre(T[n], Q) + r[j][n];
    }
    mulA(k, z, X);
    u64 bits = 0, over = 0;
    norm = 0;
    for (int i = 0; i < K; i++) {
        for (int n = 0; n < N; n++) T[n] = rsh(k.t[i][n], RG_NU_T, RG_QT) << RG_NU_T;
        ntt(T);
        for (int n = 0; n < N; n++) T[n] = mulmod(C[n], T[n]);
        intt(T);
        for (int n = 0; n < N; n++) {
            u64 y = rsh(submod(X[i][n], T[n]), RG_NU_W, RG_QW);
            u64 dlt = W[i][n] - y;
            dlt += RG_QW & neg((i64)dlt);
            h[i][n] = centre(dlt, RG_QW);
        }
    }
    for (int j = 0; j < L; j++)
        for (int n = 0; n < N; n++) {
            norm += (u128)((u64)(z[j][n] * z[j][n]));
            measure(z[j][n], RG_ZK, RG_ZMAX, bits, over);
        }
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) {
            norm += (u128)((u64)(h[i][n] * h[i][n])) << (2 * RG_NU_W);
            measure(h[i][n], RG_HK, RG_HMAX, bits, over);
        }
    // accept if the norm is within the bound, no unary part is over its cap and it fits
    return (u64)(((u128)RG_B2SQ - norm) >> 127) | (over & 1) | (neg((i64)(8 * (RG_SIGLEN - 32) - bits)) & 1);
}

/** Signs the 32-byte mu. rnd is the signer's randomness. Returns the number of attempts. */
static int sign(const Key& k, const unsigned char* mu, const unsigned char rnd[32],
                unsigned char sig[RG_SIGLEN], u64* normsq)
{
    static i64 r[RG_L][RG_N], e2[RG_K][RG_N], z[RG_L][RG_N], h[RG_K][RG_N], c[RG_N];
    static u64 W[RG_K][RG_N], S[RG_L][RG_N], C[RG_N], T[RG_N];
    unsigned char ch[32];
    for (int j = 0; j < L; j++) {
        for (int n = 0; n < N; n++) S[j][n] = red(k.s[j][n]);
        ntt(S[j]);
    }
    for (uint32_t ctr = 0;; ctr++) {
        Shake256 g;
        unsigned char d[5] = {2, (unsigned char)ctr, (unsigned char)(ctr >> 8), (unsigned char)(ctr >> 16), (unsigned char)(ctr >> 24)};
        g.absorb(rnd, 32);
        g.absorb(d, 5);

        // w = round(A r + e')
        for (int j = 0; j < L; j++) gauss_w(g, r[j]);
        for (int i = 0; i < K; i++) gauss_w(g, e2[i]);
        commit_core(k, r, e2, W);
        PUBLIC(W, sizeof(W));

        Shake256 hh;
        hh.absorb(k.tr, 32);
        hh.absorb(mu, 32);
        for (int i = 0; i < K; i++)
            for (int n = 0; n < N; n++) {
                unsigned char b[2] = {(unsigned char)W[i][n], (unsigned char)(W[i][n] >> 8)};
                hh.absorb(b, 2);
            }
        hh.squeeze(ch, 32);
        challenge(ch, c);
        for (int n = 0; n < N; n++) C[n] = red(c[n]);
        ntt(C);

        u128 norm;
        u64 bad = respond_core(k, S, r, C, W, z, h, T, norm);
        PUBLIC(&bad, sizeof(bad));
        if (bad) continue;
        PUBLIC(z, sizeof(z));
        PUBLIC(h, sizeof(h));
        PUBLIC(&norm, sizeof(norm));
        if (normsq) *normsq = (u64)norm;

        memset(sig, 0, RG_SIGLEN);
        memcpy(sig, ch, 32);
        BitW w = {sig + 32, 0};
        for (int v = 0; v < L + K; v++) {
            const i64* p = v < L ? z[v] : h[v - L];
            int kk = v < L ? RG_ZK : RG_HK;
            for (int n = 0; n < N; n++) {
                u64 a = p[n] < 0 ? (u64)(-p[n]) : (u64)p[n];
                w.bit(p[n] < 0);
                w.bits(a, kk);
                for (u64 u = a >> kk; u; u--) w.bit(1);
                w.bit(0);
            }
        }
        wipe(r, sizeof(r));
        wipe(e2, sizeof(e2));
        wipe(S, sizeof(S));
        wipe(T, sizeof(T));
        wipe(&g, sizeof(g));
        return (int)ctr + 1;
    }
}

// ---- command line

static void hex(FILE* f, const unsigned char* p, size_t n)
{
    for (size_t i = 0; i < n; i++) fprintf(f, "%02x", p[i]);
}

static void entropy(unsigned char* out, size_t n)
{
    const char* fixed = getenv("RG_SEED");
    if (fixed) {
        static uint32_t ctr = 0;
        Shake256 h;
        h.absorb((const unsigned char*)fixed, strlen(fixed));
        h.absorb((const unsigned char*)&ctr, 4);
        ctr++;
        h.squeeze(out, n);
        return;
    }
    FILE* f = fopen("/dev/urandom", "rb");
    if (!f || fread(out, 1, n, f) != n) { perror("urandom"); exit(1); }
    fclose(f);
}

static Key base_key, cur;
static unsigned char keyb[RG_KEYLEN], sigb[RG_SIGLEN];

int main(int argc, char** argv)
{
    tables();
    std::string mode = argc > 1 ? argv[1] : "";
    unsigned char seedA[RG_SEEDLEN], seed[32], rnd[32], mu[32], rho[36];
    if (mode == "vec" && argc == 7) {
        // n signatures at depths 0, step, .., depth*step: key, digest, signature, 1 for
        // verify.cpp, and the full key, the squared norm and the attempts beside them
        int n = atoi(argv[2]), depth = atoi(argv[3]), step = atoi(argv[4]);
        FILE *fv = fopen(argv[5], "w"), *ff = fopen(argv[6], "w");
        entropy(seedA, RG_SEEDLEN);
        entropy(seed, 32);
        entropy(rho, 32);
        keygen(base_key, seedA, seed, 32);
        for (int i = 0; i < n; i++) {
            cur = base_key;
            int dd = i % (depth + 1) * step;
            for (int j = 0; j < dd; j++) {
                rho[32] = (unsigned char)j; rho[33] = (unsigned char)(j >> 8);
                rho[34] = (unsigned char)i; rho[35] = (unsigned char)(i >> 8);
                tweak(cur, rho, 36);
            }
            Shake256 h;
            h.absorb((const unsigned char*)&i, sizeof(i));
            h.squeeze(mu, 32);
            entropy(rnd, 32);
            u64 nsq;
            int tries = sign(cur, mu, rnd, sigb, &nsq);
            enc_key(cur, keyb);
            hex(fv, keyb, RG_KEYLEN); fputc(' ', fv);
            hex(fv, mu, 32); fputc(' ', fv);
            hex(fv, sigb, RG_SIGLEN); fputs(" 1\n", fv);
            for (int a = 0; a < K; a++)
                for (int b = 0; b < N; b++) fprintf(ff, "%08x", (unsigned)cur.t[a][b]);
            fprintf(ff, " %llu %d %d\n", (unsigned long long)nsq, tries, dd);
        }
        fclose(fv);
        fclose(ff);
        return 0;
    }
    if (mode == "one" && (argc == 3 || argc == 4)) {
        // the key of a seed string, and with a 64-digit mu its signature beneath
        unsigned char both[RG_SEEDLEN + 32];
        Shake256 h;
        h.absorb((const unsigned char*)argv[2], strlen(argv[2]));
        h.squeeze(both, sizeof(both));
        keygen(base_key, both, both + RG_SEEDLEN, 32);
        enc_key(base_key, keyb);
        hex(stdout, keyb, RG_KEYLEN); putchar('\n');
        if (argc == 4) {
            if (strlen(argv[3]) != 64) return 2;
            for (int i = 0; i < 32; i++) {
                unsigned v;
                if (sscanf(argv[3] + 2 * i, "%2x", &v) != 1) return 2;
                mu[i] = (unsigned char)v;
            }
            entropy(rnd, 32);
            sign(base_key, mu, rnd, sigb, NULL);
            hex(stdout, sigb, RG_SIGLEN); putchar('\n');
        }
        return 0;
    }
#ifdef RG_BS2
    if (mode == "hd" && argc == 5) {
        // n signatures by descendants of the account m/44'/3'/0', each a chain of steps from
        // it: one to three, and RG_HD_DEPTH for every tenth. where i is 4 mod 10 a hardened step
        // and one more step follow. vectors: key, digest, signature, 1. side: the master seed
        // and the account's extended public key, then a path a line, a hardened index with '.
        int n = atoi(argv[2]);
        FILE *fv = fopen(argv[3], "w"), *fs = fopen(argv[4], "w");
        static unsigned char xpub[XPUBLEN];
        static Ext acct, x;
        Node m, a;
        entropy(seed, 32);
        master(m, seed, 32);
        harden(a, m, 44);
        harden(a, a, 3);
        harden(a, a, 0);
        ext_of(acct, a);
        enc_xpub(acct, xpub);
        hex(fs, seed, 32); fputc(' ', fs);
        hex(fs, xpub, XPUBLEN); fputc('\n', fs);
        for (int i = 0; i < n; i++) {
            int d = i % 10 == 9 ? RG_HD_DEPTH : 1 + i % 3;
            unsigned char pb[4 * RG_HD_DEPTH];
            entropy(pb, sizeof(pb));
            x = acct;
            fprintf(fs, "%d", d);
            for (int j = 0; j < d; j++) {
                uint32_t idx = ((uint32_t)pb[4 * j] | (uint32_t)pb[4 * j + 1] << 8 | (uint32_t)pb[4 * j + 2] << 16
                                | (uint32_t)pb[4 * j + 3] << 24) >> (i % 5 ? 20 : 1);
                if (!child(x, x, idx)) return 1;
                fprintf(fs, " %u", idx);
            }
            if (i % 10 == 4) {
                uint32_t hi = ((uint32_t)pb[40] | (uint32_t)pb[41] << 8 | (uint32_t)pb[42] << 16) + 1;
                harden_ext(x, x, hi);
                if (!child(x, x, pb[43])) return 1;
                fprintf(fs, " %u' %u", hi, (unsigned)pb[43]);
            }
            fputc('\n', fs);
            Shake256 h;
            h.absorb((const unsigned char*)&i, sizeof(i));
            h.squeeze(mu, 32);
            entropy(rnd, 32);
            sign(x.k, mu, rnd, sigb, NULL);
            enc_key(x.k, keyb);
            hex(fv, keyb, RG_KEYLEN); fputc(' ', fv);
            hex(fv, mu, 32); fputc(' ', fv);
            hex(fv, sigb, RG_SIGLEN); fputs(" 1\n", fv);
        }
        fclose(fv);
        fclose(fs);
        wipe_key(acct.k);
        wipe_key(x.k);
        wipe(&m, sizeof(m));
        wipe(&a, sizeof(a));
        return 0;
    }
    if (mode == "pub" && argc == 3) {
        // from a side file's extended public key alone: the key and the extended public key
        // of the node at each path, a line each
        FILE* fs = fopen(argv[2], "r");
        static unsigned char xpub[XPUBLEN];
        static char line[2 * XPUBLEN + 128];
        static Ext acct, x;
        if (!fs || !fgets(line, sizeof(line), fs)) return 1;
        const char* p = strchr(line, ' ');
        if (!p) return 1;
        for (size_t i = 0; i < XPUBLEN; i++) {
            unsigned v;
            if (sscanf(p + 1 + 2 * i, "%2x", &v) != 1) return 1;
            xpub[i] = (unsigned char)v;
        }
        if (!dec_xpub(acct, xpub)) { fprintf(stderr, "bad extended public key\n"); return 1; }
        while (fgets(line, sizeof(line), fs)) {
            char* e = line;
            // a path with a hardened step needs the secret
            if (strchr(line, '\'')) { puts("- -"); continue; }
            long d = strtol(e, &e, 10);
            x = acct;
            for (long j = 0; j < d; j++)
                if (!child(x, x, (uint32_t)strtoul(e, &e, 10))) return 1;
            // a node at the cap has no child, and neither has a hardened index
            if (child(x, x, 0x80000000u) || (x.depth == RG_HD_DEPTH && child(x, x, 0))) return 1;
            enc_key(x.k, keyb);
            enc_xpub(x, xpub);
            hex(stdout, keyb, RG_KEYLEN); fputc(' ', stdout);
            hex(stdout, xpub, XPUBLEN); fputc('\n', stdout);
        }
        fclose(fs);
        return 0;
    }
#endif
    if (mode == "samples" && argc == 3) {
        // n polynomials from each sampler, one value a line: "t x" and "w x"
        static i64 p[RG_N];
        entropy(seed, 32);
        Shake256 g;
        g.absorb(seed, 32);
        for (int i = 0; i < atoi(argv[2]); i++) {
            gauss_t(g, p);
            for (int n = 0; n < N; n++) printf("t %lld\n", (long long)p[n]);
            gauss_w(g, p);
            for (int n = 0; n < N; n++) printf("w %lld\n", (long long)p[n]);
        }
        return 0;
    }
    if (mode == "bench" && argc == 3) {
        int n = atoi(argv[2]), tries = 0;
        entropy(seedA, RG_SEEDLEN);
        entropy(seed, 32);
        auto t0 = std::chrono::steady_clock::now();
        keygen(base_key, seedA, seed, 32);
        auto t1 = std::chrono::steady_clock::now();
        memset(mu, 7, 32);
        for (int i = 0; i < n; i++) {
            entropy(rnd, 32);
            tries += sign(base_key, mu, rnd, sigb, NULL);
        }
        auto t2 = std::chrono::steady_clock::now();
        printf("keygen %lld us, sign %lld us each over %d, %d attempts\n",
               (long long)std::chrono::duration_cast<std::chrono::microseconds>(t1 - t0).count(),
               (long long)std::chrono::duration_cast<std::chrono::microseconds>(t2 - t1).count() / n, n, tries);
        return 0;
    }
    if (mode == "ct") {
        // for valgrind: the seeds, the tweak and the signer's randomness are undefined
        memset(seedA, 1, RG_SEEDLEN);
        memset(seed, 2, 32);
        memset(rho, 3, 32);
        memset(rnd, 4, 32);
        memset(mu, 5, 32);
        SECRET(seed, 32);
        SECRET(rho, 32);
        SECRET(rnd, 32);
        keygen(base_key, seedA, seed, 32);
        tweak(base_key, rho, 32);
        int tries = sign(base_key, mu, rnd, sigb, NULL);
        enc_key(base_key, keyb);
        wipe_key(base_key);
        hex(stdout, sigb, 32);
        printf(" %d\n", tries);
        return 0;
    }
    if (mode == "dudect" && (argc == 3 || ((argc == 4 || argc == 5) && !strcmp(argv[3], "rnd")))) {
        // Welch's t over signing time: one fixed key against a fresh key each time, in random
        // order. With rnd: one key, fixed signing randomness against fresh.
        int n = atoi(argv[2]);
        bool byrnd = argc >= 4;
        unsigned char rnd0[32];
        memset(rnd0, argc == 5 ? atoi(argv[4]) : 9, 32); // the fixed randomness, by its fill byte
        static Key fixed;
        std::vector<double> v[2];
        memset(seedA, 1, RG_SEEDLEN);
        memset(seed, 2, 32);
        memset(mu, 5, 32);
        keygen(fixed, seedA, seed, 32);
        for (int i = 0; i < n; i++) {
            unsigned char cls;
            entropy(&cls, 1);
            cls &= 1;
            entropy(rnd, 32);
            if (byrnd && !cls) memcpy(rnd, rnd0, 32);
            if (cls && !byrnd) {
                entropy(seed, 32);
                keygen(cur, seedA, seed, 32);
            }
            const Key& k = cls && !byrnd ? cur : fixed;
            auto t0 = std::chrono::steady_clock::now();
            int tries = sign(k, mu, rnd, sigb, NULL);
            auto t1 = std::chrono::steady_clock::now();
            if (tries == 1) v[cls].push_back(std::chrono::duration<double, std::micro>(t1 - t0).count());
        }
        // drop the slowest tenth of each class, which is the scheduler's
        double m[2], var[2];
        for (int c = 0; c < 2; c++) {
            std::sort(v[c].begin(), v[c].end());
            v[c].resize(v[c].size() * 9 / 10);
            m[c] = 0;
            for (double x : v[c]) m[c] += x;
            m[c] /= v[c].size();
            var[c] = 0;
            for (double x : v[c]) var[c] += (x - m[c]) * (x - m[c]);
            var[c] /= v[c].size() - 1;
        }
        double t = (m[0] - m[1]) / sqrt(var[0] / v[0].size() + var[1] / v[1].size());
        wipe_key(fixed);
        wipe_key(cur);
        printf("fixed n=%zu mean %.1f us, random n=%zu mean %.1f us, t %.2f\n", v[0].size(), m[0], v[1].size(), m[1], t);
        return 0;
    }
    fprintf(stderr, "usage: sign vec n depth step vectors full | hd n vectors side | pub side | samples n | bench n | ct | dudect n [rnd [byte]]\n");
    return 2;
}
