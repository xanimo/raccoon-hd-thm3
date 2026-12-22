// Binsec/Rel harness for the three straight-line parts of sign.cpp, on the pow2 set.
// SEG 1: add_core (keygen and tweak after sampling), secret s2 and e2.
// SEG 2: commit_core, secret r and e'.
// SEG 3: respond_core up to the accept bit, secret s and r.
// A, t, the challenge and w are concrete and come from a fixed generator. The samplers and SHAKE are not in the harness:
// ctgauss has its own binsec run and whether an attempt passes is public.
#define main sign_main
#include "../sign.cpp"
#undef main
extern "C" {
i64 sec_a[RG_L][RG_N], sec_b[RG_K][RG_N];
u64 sec_s[RG_L][RG_N];
void* memset(void* d, int c, size_t n) noexcept { volatile unsigned char* p = (volatile unsigned char*)d; while (n--) *p++ = (unsigned char)c; return d; }
void* memcpy(void* d, const void* s, size_t n) noexcept { unsigned char* p = (unsigned char*)d; const unsigned char* q = (const unsigned char*)s; while (n--) *p++ = *q++; return d; }
}
static Key hk;
static u64 hW[RG_K][RG_N], hC[RG_N], hT[RG_N];
static i64 hz[RG_L][RG_N], hh[RG_K][RG_N], hc[RG_N];
int main()
{
    tables();
    // public values from a fixed generator, so nothing symbolic reaches the setup
    u64 x = 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < K; i++)
        for (int n = 0; n < N; n++) {
            for (int j = 0; j < L; j++) { x = x * 6364136223846793005ULL + 1442695040888963407ULL; hk.A[i][j][n] = (x >> 20) % Q; }
            x = x * 6364136223846793005ULL + 1442695040888963407ULL; hk.t[i][n] = (x >> 20) % Q;
            x = x * 6364136223846793005ULL + 1442695040888963407ULL; hW[i][n] = (x >> 20) % RG_QW;
        }
#ifdef LEAK
    if (sec_a[0][0] & 1) hk.t[0][0] ^= 1; // control: a branch on a secret
#endif
#if SEG == 1
    add_core(hk, sec_a, sec_b);
#elif SEG == 2
    commit_core(hk, sec_a, sec_b, hW);
#else
    // volatile index: clang -Os vectorises this loop with compares binsec leaves symbolic
    for (volatile int i = 0; i < (int)RG_TAU; i = i + 1) hc[11 * i + 3] = (i & 1) ? -1 : 1;
    for (int n = 0; n < N; n++) hC[n] = red(hc[n]);
    ntt(hC);
    u128 norm;
    volatile u64 bad = respond_core(hk, sec_s, sec_a, hC, hW, hz, hh, hT, norm);
    (void)bad;
#endif
    exit(0);
}
