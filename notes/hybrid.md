# the quantum chain down to MLWE

`notes/qrom.md` carries `hd_all_retry_st` to an adversary that asks the hash in superposition and stops at a SelfTargetMSIS solver, whose hardness it assumes. this note goes on from there by composing three published theorems as black boxes: the measure-and-reprogram theorem of don, fehr and majenz as eprint 2026/3637 uses it, the randomized rotation of 2026/3637's theorem 1, and the measurement hiding of pretzel's theorem 5.2 (eprint 2026/2970). the result bounds the forgery chance by a Hint-MLWE advantage and one auxiliary MLWE advantage, linearly, with no MSIS and no self-target assumption. it keeps the factor (2Q+1)², so it says nothing at concrete parameters and the estimates stay where they were. of this note only membership in the valid set is in lean, in `lean/Cap.lean`, and `secant.py` computes the constants.

neither paper composes these three. 2026/3637 follows its rotation with a fourier compensation that costs 2^787 at our parameters, and pretzel reaches its theorem 5.2 by a return test whose bound is cubic in the forger's success. each step below says what the theorem needs and whether we meet it.

## the problem the chain ends on

after the reprogramming hop, the hint rewrite and the key swap of `notes/qrom.md`, the key is a uniform u, the signer answers from hints it samples itself, and the event left is `hintEv`: a fresh forgery whose rewritten vector (z, u') has A·z + u' − c·u = up w with c the oracle's answer at (u, enc μ (some pk), w) and Nm(z, u') within the bound, which `hintEv_st` states. the forgery's message is fresh, so its hash point was never one the signer programmed and c is the answer of the oracle the solver was given.

that is a solution of 2026/3637's definition 1 for F = [A | −u | I], which has the identity in fixed columns and the rest uniform. the response is y = (z, c, u'), the readout is the coordinate c, the tag is empty, the image F·y = up w stands for w since up is injective, and the message field carries (u, enc μ (some pk)). the valid set S is the responses with euclidean norm at most B = BM/2 and every coefficient at most a cap Z in absolute value, which the next sections need and which is derived below. write ε for the chance of the event, and Q for the solver's quantum queries, which are the adversary's hash queries with one base query for each redirected child query.

their definitions 4 and 6 draw the matrix uniformly and convert by an invertible block at a cost p_inv. our F is in normal form already and pretzel's theorem wants normal form, so no conversion is made here. both steps are proved for a fixed matrix: their measure-and-reprogram paragraph opens "for fixed A", their lemma 2 is "for fixed (A, ζ, d)", theorem 1 builds the collapse adversary "for the same public matrix", and what is uniform inside those proofs is the challenge, the rotation count and a dummy bit. the matrix's law enters only when they average.

## measure and reprogram

their (3), from theorem 2 of don, fehr and majenz applied to the output ((F·y, M), y): there is a two-stage adversary that fixes the image and the message, receives a fresh uniform challenge, and answers it with a valid response, with chance

    ε_ccb ≥ ε/(2Q+1)²

this is the only place the query count enters, and it is the factor no known proof removes.

## rotation

their theorem 1: from that adversary, a collapse adversary for the same matrix and valid set, which prepares a superposition of valid responses with one measured image and tells whether the response register was measured, with advantage

    ε_c ≥ ε_ccb/2 − (log₄N + 2)/N,   N = |C|

making three calls to the response circuit in expectation. our challenges have weight 39, so N = 2^192.8 and the subtracted term is 2^-186.1. this is the step that replaces rewinding, and it is linear where pretzel's own return test gives their (5.12), cubic in the success.

the three calls are an expectation: their (9) draws a scale h with chance (3/4)·4^-h and a count J below 2^h, and a stage makes 2J + 1 calls. a strict bound is had by giving a fixed answer in both worlds when h is over a cut h0, which is not in the paper and follows from its lemma 2 and lemma 3. the unmeasured term is at least ε_ccb/2 over the whole law and each summand is at most one, so the cut costs it at most the tail 4^-(h0+1), and their (12) charges the measured term 1/N a scale, so

    ε_c ≥ ε_ccb/2 − 4^-(h0+1) − (h0 + 1)/N   with at most 2·(2^(h0+1) − 1) calls

for h0 up to log₄N. with 4^-(h0+1) at most ε_ccb/4 this is ε_ccb/4 − (h0 + 1)/N in about 8·ε_ccb^(-1/2) calls, so a strict statement pays a factor two in the advantage and the square root of 1/ε_ccb in time, and the expected-time statement asks the auxiliary instance to be hard for a distinguisher of that expected time.

their proof takes the oracle onto the challenge set, and ours answers 32 bytes from which `chal` places 39 signs, which is ml-dsa-44's SampleInBall byte for byte. jackson, miller and wang's definition and 2026/3637's definition 2 make the same idealisation for dilithium. it is not needed. take the challenge to be the 32 bytes, so N' = 2^256, and let the validity test ask that the placement of the challenge equals the readout. the proof of their lemma 2 uses the uniqueness of the passing challenge in one line: for an outcome z the success projector lies in the subspace of that challenge, where the uniform state has weight 1/N. with a set T of passing challenges it lies in the subspace of T, where the uniform state has weight |T|/N', and the rest of the proof of (12) and all of (11) go through, so

    ε_c ≥ ε_ccb/2 − (log₄(1/f) + 2)·f,   f = the largest fraction of the 32 byte strings placed on one challenge

this change is ours and not in the paper. for the placement as a random function onto C a challenge has 2^63.2 preimages at the mean, and by a chernoff bound none has more than 1 + 2^-26 times that except with chance 2^-938, so f is 2^-192.8 and the subtracted term is the 2^-186.1 above. the reductions hold the placement as a fixed function they can evaluate.

## collapse to the auxiliary instance

pretzel's theorem 5.2 is stated for a uniform H = [A_h | I_m] and any reversible predicate that implies H·ξ = y, ‖ξ‖∞ < q/4 and Λ(ξ) ≤ log2 κ, for Λ(ξ) = Σ 2·t_i·log2 sec(2π·ξ_i/q), and gives

    ε_c ≤ κ·a_aux + ε_circ

with a_aux the advantage against (A_h†, A_h†·s + e) for s and e centred binomial of parameter t, and ε_circ the truncation error of their circuit, which they put under 2^-256. a collapse adversary is an adversary of their game: its first stage measures the image itself, the predicate is membership in S and always accepts, and the absolute value is had by flipping the output. our A_h is [A | −u], 5 by 5, so the instance has 1280 secret coefficients and 1280 of output.

the cap. the encoder admits |z| < 2^24 and |h| < 2^6, the rewriting to the base key adds c·s' and c·e' for the summed tweaks, and a coefficient of c·v is a signed sum of 39 coefficients of v, so at most sqrt(39)·‖v‖₂. with the rounding terms this puts every coefficient of the rewritten response under Z = 3.52·10^7, which is 0.265 of q/4. the caps are checks of the verifier and not only of the encoder: `Coeff` in the node's `raccoong.cpp`, `decode_coefficient` in raccoong-c99 and `coeff` in `verify.cpp` each refuse a unary run past the cap. `lean/Cap.lean` proves the bound in the ring of `Poly.lean`. `coeff_chal` is the step above for a challenge that is a sum of terms ±x^d at distinct d, `raccoon_cap` bounds each coefficient of z − c·s' and of the residual with the decomposition `concrete_residual` uses for the norm, and `Tpow2.cap` puts both under 35200000 at the set's numbers with the tweaks summed over 31 steps, with `cap_quarter` for four times that under q. `Tpow2.in_S` joins it to `raccoon_residual`: a signature that verifies under a derived key at the set's B, rewritten to the base key, has norm at most BM/2 and every coefficient under the cap, so the event's response is in S. its hypotheses are the ones the chain already carries, that the key is the base key plus A·s' + e' with the summed tweaks within 31 times their bounds, and two it does not: the caps on z and h, and a challenge of 39 terms at distinct exponents. the lean models neither the encoding nor the challenge map, and the three verifiers enforce both. as a check of the bound's direction, `secant.py` rewrites honest signatures under keys at depths 0, 1, 8 and 31 to the base key, and the largest coefficient is 0.181 of Z with the norm at 0.488 of B.

the sum. log sec(a)/a² increases on (0, π/2), its series having positive coefficients, so under the cap each term is at most ξ_i²·log2 sec(2πZ/q)/Z², and

    Λ(ξ) ≤ 2·t·B²·log2 sec(2πZ/q)/Z² = 4.83·t

at B/q = 0.2869, which is 1.03 times the small angle form 4π²·t·r²/ln 2 of `notes/selftarget.md`. no check of the sum is needed in the verifier, where pretzel adds one.

this is κ and not its square root. the square root belongs to the one-sided filter of pretzel's section 5.5, which is tied to their return test, and the rotation hands over a two-sided advantage. the hardness of the instance and the loss pull against each other:

| t | auxiliary mlwe | Λ | difference |
|---|---|---|---|
| 1 | 111.0 bits | 4.83 | 106.1 |
| 2 | 116.2 | 9.66 | 106.6 |
| 4 | 121.8 | 19.32 | 102.4 |
| 8 | 127.6 | 38.65 | 89.0 |

## the bound

with the terms of `notes/qrom.md` for everything before the event,

    Pr[win] ≤ (3·qs/2)·sqrt((qH + qs + 1)·p_max) + a_hint + (the query-counting terms)
              + (3/2)·sqrt(q_A·2^-256)
              + 2·(2Q+1)²·(κ·a_aux + ε_circ + (log₄N + 2)/N)

the last line is the expected-time form. the strict form has 4 for the 2 and (h0 + 1)/N for the last term, and its distinguisher calls the forger about 8·(2Q+1)/sqrt(ε) times since ε_ccb is ε/(2Q+1)².

the assumptions are Hint-MLWE and the auxiliary MLWE, both against quantum distinguishers. there is no MSIS term because nothing is extracted: a forger that answers a random challenge holds a superposition that measuring disturbs, and that is turned into a distinguisher directly. `lean/Two.lean` is therefore not used on this route. it is the extraction of pretzel's own route, which ends at MSIS and pays the cube.

at 2^64 queries the factor is 2^131, so the last line exceeds one whatever the advantages are. κ·a_aux is about 2^-107 at best, so that term passes one near Q = 2^52 and is the one that binds. the challenge term is 2^-186 and passes one near Q = 2^91. at weight 23 it was 2^-125, and the set moved to weight 39 with one bit less dropped from the key, which keeps the norm bounds where they were.

## the matrix seed

A is expanded from a 32 byte seed, so a solver handed the auxiliary challenge's matrix has to make the expansion return it. with the expansion as an oracle on the seed, it draws the seed and reprograms that one point, which the adversary is then given. proposition 2 of grilo, hövelmanns, hülsing and majenz with one reprogramming at a point of probability 2^-256 costs (3/2)·sqrt(q_A·2^-256) for q_A queries to the expansion, which is 2^-95.4 at 2^64. the seed was 16 bytes, for which the same term is 2^-31.4, and it is now the 32 of ml-dsa.

## not settled

the change to lemma 2 of 2026/3637 for a challenge of 32 bytes is argued above and has had no reader. the walk term of `notes/qrom.md` rests on a collision bound with a constant its source does not give.
