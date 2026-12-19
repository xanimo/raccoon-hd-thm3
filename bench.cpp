// Verification time of each DIP-12 algorithm against ECDSA, built against the node tree: see the readme.
#include "crypto/falcon512.h"
#include "crypto/mldsa44.h"
#include "crypto/mldsa87.h"
#include "crypto/sha256.h"
#include "crypto/shrincs.h"
#include "crypto/slhdsa_sha2_128s.h"
#include <secp256k1.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <vector>
typedef std::chrono::steady_clock Clk;
typedef std::vector<unsigned char> V;
static double us(Clk::time_point a, Clk::time_point b) { return std::chrono::duration<double, std::micro>(b - a).count(); }
static void H(const char* tag, int i, int j, unsigned char* out, size_t n) {
    unsigned char h[32]; size_t off = 0; int c = 0;
    while (off < n) { CSHA256().Write((const unsigned char*)tag, strlen(tag)).Write((unsigned char*)&i, 4).Write((unsigned char*)&j, 4).Write((unsigned char*)&c, 4).Finalize(h); size_t k = std::min<size_t>(32, n - off); memcpy(out + off, h, k); off += k; c++; }
}
static double ecdsa;
// best of REP for each signature, then mean, min and max over signatures
static void run(const char* name, const std::vector<std::function<bool()> >& f, int rep) {
    std::vector<double> v;
    for (size_t i = 0; i < f.size(); i++) { double b = 1e18; for (int r = 0; r < rep; r++) { Clk::time_point a = Clk::now(); bool ok = f[i](); Clk::time_point e = Clk::now(); if (!ok) { printf("%s: verify failed\n", name); exit(5); } b = std::min(b, us(a, e)); } v.push_back(b); }
    double m = 0; for (double x : v) m += x; m /= v.size(); std::sort(v.begin(), v.end());
    printf("%-20s n=%zu mean %8.1f us min %8.1f max %8.1f | x ECDSA mean %6.2f max %6.2f\n", name, v.size(), m, v.front(), v.back(), m / ecdsa, v.back() / ecdsa);
}
int main(int argc, char** argv) {
    int N = argc > 1 ? atoi(argv[1]) : 40, REP = 25;
    static const unsigned char ctx[] = "dogecoin-checksigpq-v1"; size_t cl = sizeof(ctx) - 1;
    secp256k1_context* c = secp256k1_context_create(SECP256K1_CONTEXT_SIGN | SECP256K1_CONTEXT_VERIFY);
    const int E = 2000; std::vector<V> epk(E), esig(E), emsg(E);
    for (int i = 0; i < E; i++) {
        unsigned char sk[32], m[32]; H("esk", i, 0, sk, 32); H("emsg", i, 0, m, 32);
        secp256k1_pubkey pk; secp256k1_ecdsa_signature sg; if (!secp256k1_ec_pubkey_create(c, &pk, sk) || !secp256k1_ecdsa_sign(c, &sg, m, sk, NULL, NULL)) return 1;
        unsigned char b[80]; size_t l = 33; secp256k1_ec_pubkey_serialize(c, b, &l, &pk, SECP256K1_EC_COMPRESSED); epk[i].assign(b, b + l);
        l = 80; secp256k1_ecdsa_signature_serialize_der(c, b, &l, &sg); esig[i].assign(b, b + l); emsg[i].assign(m, m + 32);
    }
    ecdsa = 1e18;
    for (int r = 0; r < 15; r++) {
        Clk::time_point a = Clk::now(); int ok = 0;
        for (int i = 0; i < E; i++) { secp256k1_pubkey pk; secp256k1_ecdsa_signature sg;
            ok += secp256k1_ec_pubkey_parse(c, &pk, epk[i].data(), epk[i].size()) && secp256k1_ecdsa_signature_parse_der(c, &sg, esig[i].data(), esig[i].size()) && secp256k1_ecdsa_verify(c, &sg, emsg[i].data(), &pk); }
        if (ok != E) return 2; ecdsa = std::min(ecdsa, us(a, Clk::now()) / E);
    }
    printf("ecdsa verify %.2f us (best of 15 passes over %d)\n", ecdsa, E);
    std::vector<std::function<bool()> > f44, f87, fslh, fshr, ffal;
    const int KEYS = 4;
    for (int k = 0; k < KEYS; k++) {
        unsigned char seed[48], rnd[32] = {0};
        V pk44(MLDSA44_PUBLICKEY_BYTES), sk44(MLDSA44_SECRETKEY_BYTES), pk87(MLDSA87_PUBLICKEY_BYTES), sk87(MLDSA87_SECRETKEY_BYTES);
        V pks(32), sks(64), pkh(SHRINCS_PUBLICKEY_BYTES), skh(SHRINCS_SECRETKEY_BYTES), pkf(897), skf(1281);
        H("s44", k, 0, seed, 48); MLDSA44KeyGen(seed, pk44.data(), sk44.data());
        H("s87", k, 0, seed, 48); MLDSA87KeyGen(seed, pk87.data(), sk87.data());
        H("slh", k, 0, seed, 48); SLHDSASHA2128sKeyGen(seed, pks.data(), sks.data());
        H("shr", k, 0, seed, 48); ShrincsKeyGen(seed, pkh.data(), skh.data());
        H("fal", k, 0, seed, 48); Falcon512KeyGen(seed, pkf.data(), skf.data());
        for (int i = 0; i < N / KEYS; i++) {
            V m(32); H("msg", k, i, m.data(), 32);
            V a(MLDSA44_SIG_BYTES), b(MLDSA87_SIG_BYTES), s(SLHDSA_SHA2_128S_SIG_BYTES), h(SHRINCS_STATELESS_SIG_BYTES), fs(FALCON512_SIGN_MAX_SIG_BYTES);
            if (!MLDSA44Sign(sk44.data(), m.data(), 32, ctx, cl, rnd, a.data()) || !MLDSA87Sign(sk87.data(), m.data(), 32, ctx, cl, rnd, b.data())) return 3;
            if (!SLHDSASHA2128sSign(sks.data(), m.data(), 32, ctx, cl, NULL, s.data()) || !ShrincsSignStateless(skh.data(), m.data(), 32, ctx, cl, NULL, h.data())) return 4;
            unsigned char nonce[40], fseed[48]; H("fn", k, i, nonce, 40); H("fs", k, i, fseed, 48); size_t fl = fs.size();
            if (!Falcon512Sign(skf.data(), m.data(), 32, nonce, fseed, fs.data(), &fl)) return 6;
            fs.resize(fl);
            f44.push_back([=] { return MLDSA44Verify(pk44.data(), pk44.size(), m.data(), 32, ctx, cl, a.data(), a.size()); });
            f87.push_back([=] { return MLDSA87Verify(pk87.data(), pk87.size(), m.data(), 32, ctx, cl, b.data(), b.size()); });
            fslh.push_back([=] { return SLHDSASHA2128sVerify(pks.data(), 32, m.data(), 32, ctx, cl, s.data(), s.size()); });
            fshr.push_back([=] { return ShrincsVerify(pkh.data(), pkh.size(), m.data(), 32, ctx, cl, h.data(), h.size()); });
            ffal.push_back([=] { return Falcon512Verify(pkf.data(), pkf.size(), m.data(), 32, fs.data(), fs.size()); });
        }
    }
    run("Falcon-512", ffal, REP); run("ML-DSA-44", f44, REP); run("ML-DSA-87", f87, REP);
    run("SLH-DSA-SHA2-128s", fslh, REP); run("SHRINCS stateless", fshr, REP);
    return 0;
}
