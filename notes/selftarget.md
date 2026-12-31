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

this favours us, because the quantity is the response coefficient over the modulus and ours is small: our coefficients have width 2^20.5 under a modulus of 2^29, where pretzel's caps sit at 450 under 7681. `secant.py` signs with the toy signer at tpow2 and evaluates Λ on z together with the hint scaled by 2^ν_w, at an auxiliary CBD parameter of 8, whose deviation of 2 is where the auxiliary instance reaches 127.6 bits in the table above. honest signatures give Λ between 7.86 and 8.89, and the largest honest coefficient is 0.047 of q/4.

the worst case needs no new check. our l2 bound and the encoder's coefficient cap of 2^24 together allow at most 29 coefficients at that cap, which is Λ ≤ 13.2. so κ ≤ 2^13.2 and sqrt(κ) ≤ 2^6.6 hold for everything our verifier already accepts, where pretzel had to add a check to get 2^69.

## what this is and is not

this is the quantity their loss depends on, computed at our parameters. it is not a proof that their reduction applies. their theorem 5.1 extracts from two-strong-special soundness against a key structured as H·s = 0, their response blocks and auxiliary noise are matched to that structure, and our hint and rounding have no counterpart there. transplanting it means redoing their section 5, not substituting numbers into it.

also not checked: whether the Hint-MLWE hop composes with either paper's auxiliary instance; whether our accept set admits the efficient coherent membership test 2026/3637's definition 1 requires; 2026/3637's section 7 adaptive radius argument, read only in outline; and pretzel's sections 5.4 and 5.5 beyond their technical overview.
