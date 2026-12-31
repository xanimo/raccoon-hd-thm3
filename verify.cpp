// A verifier for the toy Raccoon-G of toy.py: decodes a key and a signature from bytes and
// checks them. Constants come from params.h, which toy.py writes. Not reviewed, not constant
// time (a verifier handles no secret), and the scheme is not a standard.
//
//   g++ -O2 -o verify verify.cpp && ./verify vectors.txt
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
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

typedef uint64_t u64;
typedef int64_t i64;
static const u64 Q = RG_Q;
static const int N = RG_N, K = RG_K, L = RG_L;

// ---- SHAKE256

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
    u64 a0 = s[0], a1 = s[1], a2 = s[2], a3 = s[3], a4 = s[4], a5 = s[5], a6 = s[6], a7 = s[7], a8 = s[8], a9 = s[9], a10 = s[10], a11 = s[11], a12 = s[12], a13 = s[13], a14 = s[14], a15 = s[15], a16 = s[16], a17 = s[17], a18 = s[18], a19 = s[19], a20 = s[20], a21 = s[21], a22 = s[22], a23 = s[23], a24 = s[24];
    u64 b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, c0, c1, c2, c3, c4, d;
    for (int r = 0; r < 24; r++) {
        c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
        d = c4 ^ rotl(c1, 1); a0 ^= d; a5 ^= d; a10 ^= d; a15 ^= d; a20 ^= d;
        d = c0 ^ rotl(c2, 1); a1 ^= d; a6 ^= d; a11 ^= d; a16 ^= d; a21 ^= d;
        d = c1 ^ rotl(c3, 1); a2 ^= d; a7 ^= d; a12 ^= d; a17 ^= d; a22 ^= d;
        d = c2 ^ rotl(c4, 1); a3 ^= d; a8 ^= d; a13 ^= d; a18 ^= d; a23 ^= d;
        d = c3 ^ rotl(c0, 1); a4 ^= d; a9 ^= d; a14 ^= d; a19 ^= d; a24 ^= d;
        b0 = a0;
        b16 = rotl(a5, 36);
        b7 = rotl(a10, 3);
        b23 = rotl(a15, 41);
        b14 = rotl(a20, 18);
        b10 = rotl(a1, 1);
        b1 = rotl(a6, 44);
        b17 = rotl(a11, 10);
        b8 = rotl(a16, 45);
        b24 = rotl(a21, 2);
        b20 = rotl(a2, 62);
        b11 = rotl(a7, 6);
        b2 = rotl(a12, 43);
        b18 = rotl(a17, 15);
        b9 = rotl(a22, 61);
        b5 = rotl(a3, 28);
        b21 = rotl(a8, 55);
        b12 = rotl(a13, 25);
        b3 = rotl(a18, 21);
        b19 = rotl(a23, 56);
        b15 = rotl(a4, 27);
        b6 = rotl(a9, 20);
        b22 = rotl(a14, 39);
        b13 = rotl(a19, 8);
        b4 = rotl(a24, 14);
        a0 = b0 ^ (~b1 & b2);
        a1 = b1 ^ (~b2 & b3);
        a2 = b2 ^ (~b3 & b4);
        a3 = b3 ^ (~b4 & b0);
        a4 = b4 ^ (~b0 & b1);
        a5 = b5 ^ (~b6 & b7);
        a6 = b6 ^ (~b7 & b8);
        a7 = b7 ^ (~b8 & b9);
        a8 = b8 ^ (~b9 & b5);
        a9 = b9 ^ (~b5 & b6);
        a10 = b10 ^ (~b11 & b12);
        a11 = b11 ^ (~b12 & b13);
        a12 = b12 ^ (~b13 & b14);
        a13 = b13 ^ (~b14 & b10);
        a14 = b14 ^ (~b10 & b11);
        a15 = b15 ^ (~b16 & b17);
        a16 = b16 ^ (~b17 & b18);
        a17 = b17 ^ (~b18 & b19);
        a18 = b18 ^ (~b19 & b15);
        a19 = b19 ^ (~b15 & b16);
        a20 = b20 ^ (~b21 & b22);
        a21 = b21 ^ (~b22 & b23);
        a22 = b22 ^ (~b23 & b24);
        a23 = b23 ^ (~b24 & b20);
        a24 = b24 ^ (~b20 & b21);
        a0 ^= RC[r];
    }
    s[0] = a0; s[1] = a1; s[2] = a2; s[3] = a3; s[4] = a4; s[5] = a5; s[6] = a6; s[7] = a7; s[8] = a8; s[9] = a9; s[10] = a10; s[11] = a11; s[12] = a12; s[13] = a13; s[14] = a14; s[15] = a15; s[16] = a16; s[17] = a17; s[18] = a18; s[19] = a19; s[20] = a20; s[21] = a21; s[22] = a22; s[23] = a23; s[24] = a24;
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

// ---- the ring

static u64 powm(u64 b, u64 e)
{
    u64 r = 1;
    for (b %= Q; e; e >>= 1, b = b * b % Q)
        if (e & 1) r = r * b % Q;
    return r;
}

static u64 TW[RG_N], ITW[RG_N];
// twiddles of each stage in order, with floor(w 2^32 / Q) beside each for a multiply without division
static u64 ZF[RG_N], ZFS[RG_N], ZI[RG_N], ZIS[RG_N];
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
            ZF[o] = x; ZFS[o] = (x << 32) / Q;
            ZI[o] = y; ZIS[o] = (y << 32) / Q;
            x = x * wl % Q; y = y * iwl % Q;
        }
    }
}

// a * w mod Q for a < 2^32, with ws = floor(w 2^32 / Q)
static inline u64 mulw(u64 a, u64 w, u64 ws)
{
    u64 r = a * w - ((a * ws) >> 32) * Q;
    return r >= Q ? r - Q : r;
}

static void fft(u64* a, const u64* z, const u64* zs)
{
    for (int i = 0; i < N; i++)
        if (i < BR[i]) std::swap(a[i], a[BR[i]]);
    int o = 0;
    for (int len = 2; len <= N; o += len / 2, len <<= 1) {
        for (int i = 0; i < N; i += len) {
            for (int k = 0; k < len / 2; k++) {
                u64 u = a[i + k], v = mulw(a[i + k + len / 2], z[o + k], zs[o + k]);
                a[i + k] = u + v >= Q ? u + v - Q : u + v;
                a[i + k + len / 2] = u >= v ? u - v : u + Q - v;
            }
        }
    }
}

static void ntt(u64* a)
{
    for (int i = 0; i < N; i++) a[i] = a[i] * TW[i] % Q;
    fft(a, ZF, ZFS);
}

static void intt(u64* a)
{
    fft(a, ZI, ZIS);
    for (int i = 0; i < N; i++) a[i] = a[i] * ITW[i] % Q;
}

// ---- bytes

struct Bits {
    const unsigned char* p;
    size_t n, pos;
    bool ok;
    Bits(const unsigned char* p_, size_t bytes) : p(p_), n(8 * bytes), pos(0), ok(true) {}
    unsigned bit()
    {
        if (pos >= n) { ok = false; return 0; }
        unsigned b = (p[pos / 8] >> (pos % 8)) & 1;
        pos++;
        return b;
    }
    u64 bits(int k)
    {
        u64 v = 0;
        for (int i = 0; i < k; i++) v |= (u64)bit() << i;
        return v;
    }
};

// A sign bit, k low bits and the rest in unary. A zero has no negative form.
static bool coeff(Bits& b, int k, unsigned top, i64& out)
{
    unsigned neg = b.bit();
    u64 a = b.bits(k);
    unsigned hi = 0;
    while (b.bit()) {
        if (++hi > top) return false;
    }
    a |= (u64)hi << k;
    if (!b.ok || (neg && a == 0)) return false;
    out = neg ? -(i64)a : (i64)a;
    return true;
}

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

/** key is seed, identifier and rounded key. mu is 32 bytes. */
bool raccoon_verify(const unsigned char* key, size_t keylen, const unsigned char* mu,
                    const unsigned char* sig, size_t siglen)
{
    if (keylen != RG_KEYLEN || siglen != RG_SIGLEN) return false;
    static u64 T[RG_K][RG_N], Z[RG_L][RG_N], A[RG_N], C[RG_N], X[RG_K][RG_N];
    static i64 z[RG_L][RG_N], h[RG_K][RG_N], c[RG_N];

    // the rounded key, scaled back
    Bits kb(key + RG_SEEDLEN + 32, keylen - RG_SEEDLEN - 32);
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) {
            u64 v = kb.bits(RG_QTBITS);
            if (v >= RG_QT) return false;
            T[i][n] = (v << RG_NU_T) % Q;
        }
    if (!kb.ok || kb.pos != kb.n) return false;

    // z, h and zero padding
    Bits sb(sig + 32, siglen - 32);
    unsigned __int128 norm = 0;
    for (int i = 0; i < L; i++)
        for (int n = 0; n < N; n++) {
            if (!coeff(sb, RG_ZK, RG_ZMAX, z[i][n])) return false;
            norm += (unsigned __int128)(z[i][n] * z[i][n]);
        }
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) {
            if (!coeff(sb, RG_HK, RG_HMAX, h[i][n])) return false;
            norm += (unsigned __int128)(h[i][n] * h[i][n]) << (2 * RG_NU_W);
        }
    while (sb.pos < sb.n)
        if (sb.bit()) return false;
    if (norm > (unsigned __int128)RG_B2SQ) return false;

    // X = A z - c 2^nu_t t^
    challenge(sig, c);
    for (int n = 0; n < N; n++) C[n] = c[n] < 0 ? Q - 1 : (u64)c[n];
    ntt(C);
    for (int j = 0; j < L; j++) {
        for (int n = 0; n < N; n++) Z[j][n] = z[j][n] < 0 ? Q - (u64)(-z[j][n]) : (u64)z[j][n];
        ntt(Z[j]);
    }
    for (int i = 0; i < K; i++) {
        ntt(T[i]);
        for (int n = 0; n < N; n++) X[i][n] = Q - C[n] * T[i][n] % Q;
        for (int j = 0; j < L; j++) {
            expandA(key, i, j, A);
            for (int n = 0; n < N; n++) X[i][n] = (X[i][n] + A[n] * Z[j][n]) % Q;
        }
        intt(X[i]);
    }

    // the commitment, and its hash under the key's identifier
    Shake256 hh;
    hh.absorb(key + RG_SEEDLEN, 32);
    hh.absorb(mu, 32);
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) {
            i64 w = (i64)(((X[i][n] + (1ULL << (RG_NU_W - 1))) >> RG_NU_W) % RG_QW) + h[i][n];
            w %= (i64)RG_QW;
            if (w < 0) w += RG_QW;
            unsigned char b[2] = {(unsigned char)w, (unsigned char)(w >> 8)};
            hh.absorb(b, 2);
        }
    unsigned char out[32];
    hh.squeeze(out, 32);
    return memcmp(out, sig, 32) == 0;
}

static std::vector<unsigned char> unhex(const std::string& s)
{
    std::vector<unsigned char> v(s.size() / 2);
    for (size_t i = 0; i < v.size(); i++) v[i] = (unsigned char)strtoul(s.substr(2 * i, 2).c_str(), NULL, 16);
    return v;
}

int main(int argc, char** argv)
{
    if (argc < 2) return 2;
    tables();
    std::ifstream f(argv[1]);
    std::string k, m, s;
    int want, n = 0, bad = 0, valid = 0;
    std::vector<std::vector<unsigned char> > keys, mus, sigs;
    while (f >> k >> m >> s >> want) {
        std::vector<unsigned char> key = unhex(k), mu = unhex(m), sig = unhex(s);
        bool got = mu.size() == 32 && raccoon_verify(key.data(), key.size(), mu.data(), sig.data(), sig.size());
        n++;
        if (got != (want == 1)) { bad++; printf("vector %d: got %d, want %d\n", n, (int)got, want); }
        if (want == 1) { valid++; keys.push_back(key); mus.push_back(mu); sigs.push_back(sig); }
    }
    printf("%d vectors, %d valid, %d mismatches\n", n, valid, bad);
    if (argc > 2 && !keys.empty()) {
        int reps = atoi(argv[2]), okc = 0;
        auto t0 = std::chrono::steady_clock::now();
        for (int r = 0; r < reps; r++)
            for (size_t i = 0; i < keys.size(); i++)
                okc += raccoon_verify(keys[i].data(), keys[i].size(), mus[i].data(), sigs[i].data(), sigs[i].size());
        double us = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - t0).count();
        printf("%d verifications, %.1f us each\n", okc, us / okc);
    }
    return bad != 0;
}
