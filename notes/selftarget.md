# whether the self-target assumption can be discharged at our parameters

`notes/qrom.md` ends by assuming SelfTargetMSIS against a quantum adversary, since the last step of `hd_all_retry_st` leaves a solver that asks H in superposition and nothing in the chain discharges it. two papers remove that assumption, by different routes. this note asks what each costs at our numbers. the second is much the cheaper, and cheap enough to be worth pursuing. `selftarget.py` and `secant.py` compute everything below.

both routes leave the query factor alone. the bound in either case carries the measure-and-reprogram (2Q+1)², which is 2^130 at 2^64 queries, so neither gives a bound that says anything at concrete parameters, and the parameters still come from attack estimates. that is where pretzel's own authors leave their scheme and where the dilithium specification leaves ml-dsa. what is at stake is the assumption, not the estimate.

## we fit the statement

eprint 2026/3637's definition 1 places the identity in fixed columns of F, samples the other columns uniformly, takes the response in a set contained in an l_p ball, and reads the challenge off a public map of the response. our verification is A·z + u − c·t = w, so F is [A | I | −t] with the response (z, u, c) and the challenge in the last coordinate, which is their definition 2 with an empty tag and p = 2. the set may impose block constraints beyond the ball, so a verifier that also checks coordinates is allowed. their corollary 2 needs q ≡ 1 mod 2n and ours is 531628033 ≡ 1 mod 512.

the public key column is not uniform, so the reduction wants it replaced first. our chain already moves the key, at `hd_le_hmlwe_st`, though to a Hint-MLWE instance rather than to the uniform-secret, gaussian-error instance of their definition 7. whether those compose is not checked here.

## the fourier route is far too expensive

the loss of their theorem 2 is K = exp(Λ), with Λ of their (15) proportional to r², for r the radius of the valid responses over q. for dilithium that is the verifier's own bound, and as a check on their (6) and (15), `selftarget.py` reproduces their table 2 row for dilithium-2, K = 2^14.409312 at s = 0.413218, at r = 0.7695 where the verifier's sqrt(n·ℓ)·γ₁/q is 0.7507. the remaining 2.5% is where their section 7.2 bounds an adaptively chosen response. their σ is the theta convention of their (6), p(j) proportional to exp(−πj²/σ²), so the deviation a lattice estimate wants is not σ, and conflating the two moves the answer by orders of magnitude.

on tpow2 the verifier's bound is B2/q = 0.1704 and the self-target radius, half of B_MSIS as `estimate.py` takes it, is r = 0.2973. K then rises steeply in the width while the auxiliary instance needs width to be hard at our modulus:

| s | log2 K | auxiliary mlwe |
|---|---|---|
| 0.28 | 0.9 | 98.4 bits |
| 0.59 | 6.3 | 108.3 |
| 0.80 | 20.1 | 112.7 |
| 1.20 | 101.9 | 119.1 |
| 1.99 | 786.6 | 127.6 |

a 128-bit auxiliary instance costs 2^787, so on top of the query factor this route is hopeless at our parameters, and our smaller r buys only a constant.

## the secant route is cheap, because our modulus is large

pretzel, eprint 2026/2970, removes the same assumption by inverting the partial dephasing of the auxiliary phase rather than requiring it to be almost undisturbed, which is what forces the large modulus elsewhere. its cost is κ = 2^Λ for

    Λ(ξ) = Σ 2·t_i·log2 sec(2π·ξ_i/q)

with t_i the CBD parameter of the auxiliary error on that block, and the sharpened form of their section 5.5 pays sqrt(κ). log2 sec blows up at q/4, so an l2 bound alone does not cap Λ and their verifier checks the sum itself, at log2 κ = 69 for pretzel-(4,3) at q = 7681.

their theorem 5.2 is the part we would use and it is generic: it fixes a uniform H = [A_h | I_m] and any reversible predicate implying ‖ξ‖∞ < q/4, Hξ = y and Λ(ξ) ≤ log2 κ, and nothing in it mentions their sampler, their quantizer or their rejection loop.

over the l2 ball of radius B cut by an l∞ cap Z, log2 sec being convex, the worst case puts B²/Z² coefficients at the cap. in the small angle regime the cap cancels and

    Λ_max = 4π²·t·r²/ln 2,   r = B/q,

which `secant.py` checks against the exact count at two caps. this is linear in t where the fourier route is exponential in the auxiliary width, and that is the whole of the difference between them.

the radius is the rewritten response at the base key, r = 0.2973, and not the verifier's 0.1704. a forgery under a derived key is rewritten to the base key before anything is extracted, since the chain binds the child's key into the hash input rather than targeting the child, and that rewriting is what the depth cap pays for. honest signatures at the verifier's radius give Λ between 7.86 and 8.89 at t = 8, which is the number to quote for what the signer produces, not for what the reduction must tolerate.

the auxiliary instance after the key swap is A_h = [A | −u] of 5 by 5, so 1280 secret coefficients and 1280 of output. its hardness and the loss pull against each other:

| t | auxiliary mlwe | Λ | sqrt(κ) | difference |
|---|---|---|---|---|
| 2 | 116.2 bits | 10.1 | 2^5.0 | 111.2 |
| 3 | 119.4 | 15.1 | 2^7.6 | 111.9 |
| 4 | 121.8 | 20.1 | 2^10.1 | 111.7 |
| 8 | 127.6 | 40.3 | 2^20.1 | 107.5 |
| 16 | 134.0 | 80.5 | 2^40.3 | 93.8 |

so this step tops out near 112 bits at t = 3, well under the 128 the rest of the set carries. against the (2Q+1)² that neither route removes it makes no difference to any concrete claim, and it would matter only to someone wanting the bound itself to say something.

## the adaptivity caveat does not bite us

their theorem 5.2 requires honestly generated keys and they say plainly that it does not give adaptive collapsing, with the attack: an adversary that chooses the key column to be zero knows the kernel vector (1, 0, 0) and prepares two accepted responses that differ by it, so it tells a measured register from an unmeasured one with advantage 1/2. an extended public key hands out a family of related keys, so the question is whether that reaches the same place.

it does not, for three reasons that are worth keeping separate.

the adversary never supplies a key. every key descends from an honest master seed by a deterministic public function, so the choice their attack needs is not available.

what an xpub holder learns is a relation between two key columns and not a kernel vector of either. derivation gives t' = t + A·s₂ + e₂ with (s₂, e₂) short and public, so the holder knows A·s₂ + e₂ − t' + t = 0. a kernel vector of [A | −t' | I] on its own needs either a short SIS solution for [A | I] or the child's own secret, and the xpub gives neither. hardened children are further out of reach, since their derivation needs the secret.

the target matrix is never a child's. `hintEv_st` extracts at the base key, with the child's key bound into the hash input through enc, so there is one H for the whole family. that also means no factor is paid for guessing which key is attacked, which is what pretzel's shell-conditioning spends 1.025 on.

what is left is not a collapsing question. the reduction still has to program the derivation hash so the base key carries the auxiliary challenge, which is `hd_kdf_st` classically. quantumly that hash is the one an xpub holder evaluates offline, so its query budget is the full 2^64 and not the model's 2^20, which `notes/qrom.md` already records.

## what this is and is not

this is the quantity their loss depends on, computed at our parameters. it is not a proof that their reduction applies. their theorem 5.1 extracts from two-strong-special soundness against a key structured as H·s = 0, their response blocks and auxiliary noise are matched to that structure, and our hint and rounding have no counterpart there. transplanting it means redoing their section 5, not substituting numbers into it.

the extraction half of that is done and is in lean. `two_msis` in `lean/Two.lean` is our counterpart of their theorem 5.1: two accepted responses on one commitment that differ anywhere give a nonzero kernel vector of [A | I | −t] within twice the bound, whether or not the challenges differ, and `hintEv_two_handle` states it for two forgeries under one handle at the base key, where the hint and the rounding cancel because both responses reconstruct the same commitment. what remains is their sections 5.3 to 5.5 against our signing oracle, which is the part that produces the two responses from one quantum forger.

`notes/hybrid.md` does the rest by a different composition, which follows the measure-and-reprogram step with the rotation of 2026/3637 and then pretzel's theorem 5.2, so it is linear in the forger's success where pretzel's own route is cubic, pays κ and not its square root, and never extracts.

also not checked: whether the Hint-MLWE hop composes with either paper's auxiliary instance; whether our accept set admits the efficient coherent membership test 2026/3637's definition 1 requires; 2026/3637's section 7 adaptive radius argument, read only in outline; and pretzel's sections 5.4 and 5.5 beyond their technical overview.
