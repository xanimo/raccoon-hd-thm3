# the quantum chain down to MLWE

`notes/qrom.md` carries `hd_all_retry_st` to an adversary that asks the hash in superposition and stops at a SelfTargetMSIS solver, whose hardness it assumes. this note goes on from there by composing three published theorems as black boxes: the measure-and-reprogram theorem of don, fehr and majenz as eprint 2026/3637 uses it, the randomized rotation of 2026/3637's theorem 1, and the measurement hiding of pretzel's theorem 5.2 (eprint 2026/2970). the result bounds the forgery chance by a Hint-MLWE advantage and one auxiliary MLWE advantage, linearly, with no MSIS and no self-target assumption. it keeps the factor (2Q+1)², so it says nothing at concrete parameters and the estimates stay where they were. nothing here is in lean, and `secant.py` computes the constants.

neither paper composes these three. 2026/3637 follows its rotation with a fourier compensation that costs 2^787 at our parameters, and pretzel reaches its theorem 5.2 by a return test whose bound is cubic in the forger's success. each step below says what the theorem needs and whether we meet it.

## the problem the chain ends on

after the reprogramming hop, the hint rewrite and the key swap of `notes/qrom.md`, the key is a uniform u, the signer answers from hints it samples itself, and the event left is `hintEv`: a fresh forgery whose rewritten vector (z, u') has A·z + u' − c·u = up w with c the oracle's answer at (u, enc μ (some pk), w) and Nm(z, u') within the bound, which `hintEv_st` states. the forgery's message is fresh, so its hash point was never one the signer programmed and c is the answer of the oracle the solver was given.

that is a solution of 2026/3637's definition 1 for F = [A | −u | I], which has the identity in fixed columns and the rest uniform. the response is y = (z, c, u'), the readout is the coordinate c, the tag is empty, the image F·y = up w stands for w since up is injective, and the message field carries (u, enc μ (some pk)). the valid set S is the responses with euclidean norm at most B = BM/2 and every coefficient at most a cap Z in absolute value, which the next sections need and which is derived below. write ε for the chance of the event, and Q for the solver's quantum queries, which are the adversary's hash queries with one base query for each redirected child query.

their definitions 4 and 6 draw the matrix uniformly and convert by an invertible block at a cost p_inv. our F is in normal form already and pretzel's theorem wants normal form, so no conversion is made here. this rests on my reading that the measure-and-reprogram step and theorem 1 are proved for a fixed matrix, which their proofs do by conditioning on it and which neither states as such.

## measure and reprogram

their (3), from theorem 2 of don, fehr and majenz applied to the output ((F·y, M), y): there is a two-stage adversary that fixes the image and the message, receives a fresh uniform challenge, and answers it with a valid response, with chance

    ε_ccb ≥ ε/(2Q+1)²

this is the only place the query count enters, and it is the factor no known proof removes.

## rotation

their theorem 1: from that adversary, a collapse adversary for the same matrix and valid set, which prepares a superposition of valid responses with one measured image and tells whether the response register was measured, with advantage

    ε_c ≥ ε_ccb/2 − (log₄N + 2)/N,   N = |C|

making three calls to the response circuit in expectation. our challenges have weight 23, so N = 2^131.1 and the subtracted term is 2^-125.0. this is the step that replaces rewinding, and it is linear where pretzel's own return test gives their (5.12), cubic in the success.

it needs the challenge uniform on C. the oracle answers in Ch and ch maps that to a challenge, so this wants ch to be a bijection onto C, or the non-uniformity of ch of a uniform value accounted for. `St.lean` needs no such thing, and it is not settled here.

## collapse to the auxiliary instance

pretzel's theorem 5.2 is stated for a uniform H = [A_h | I_m] and any reversible predicate that implies H·ξ = y, ‖ξ‖∞ < q/4 and Λ(ξ) ≤ log2 κ, for Λ(ξ) = Σ 2·t_i·log2 sec(2π·ξ_i/q), and gives

    ε_c ≤ κ·a_aux + ε_circ

with a_aux the advantage against (A_h†, A_h†·s + e) for s and e centred binomial of parameter t, and ε_circ the truncation error of their circuit, which they put under 2^-256. a collapse adversary is an adversary of their game: its first stage measures the image itself, the predicate is membership in S and always accepts, and the absolute value is had by flipping the output. our A_h is [A | −u], 5 by 5, so the instance has 1280 secret coefficients and 1280 of output.

the cap. the encoder admits |z| < 2^24 and |h| < 2^6, the rewriting to the base key adds c·s' and c·e' for the summed tweaks, and a coefficient of c·v is a signed sum of 23 coefficients of v, so at most sqrt(23)·‖v‖₂. with the rounding terms this puts every coefficient of the rewritten response under Z = 3.53·10^7, which is 0.265 of q/4. this is derived by hand in `secant.py` and is not in lean, and it uses the encoder's caps, which the lean statements do not model. i have not checked that the node's decoder refuses a longer unary run than the encoder writes, and if it does not, the cap is a check the verifier needs.

the sum. log sec(a)/a² increases on (0, π/2), its series having positive coefficients, so under the cap each term is at most ξ_i²·log2 sec(2πZ/q)/Z², and

    Λ(ξ) ≤ 2·t·B²·log2 sec(2πZ/q)/Z² = 5.19·t

at B/q = 0.2973, which is 1.03 times the small angle form 4π²·t·r²/ln 2 of `notes/selftarget.md`. no check of the sum is needed in the verifier, where pretzel adds one.

this is κ and not its square root. the square root belongs to the one-sided filter of pretzel's section 5.5, which is tied to their return test, and the rotation hands over a two-sided advantage. the hardness of the instance and the loss pull against each other:

| t | auxiliary mlwe | Λ | difference |
|---|---|---|---|
| 1 | 111.0 bits | 5.19 | 105.8 |
| 2 | 116.2 | 10.37 | 105.8 |
| 4 | 121.8 | 20.75 | 101.0 |
| 8 | 127.6 | 41.50 | 86.1 |

## the bound

with the terms of `notes/qrom.md` for everything before the event,

    Pr[win] ≤ (3·qs/2)·sqrt((qH + qs + 1)·p_max) + a_hint + (the query-counting terms)
              + 2·(2Q+1)²·(κ·a_aux + ε_circ + (log₄N + 2)/N)

the assumptions are Hint-MLWE and the auxiliary MLWE, both against quantum distinguishers. there is no MSIS term because nothing is extracted: a forger that answers a random challenge holds a superposition that measuring disturbs, and that is turned into a distinguisher directly. `lean/Two.lean` is therefore not used on this route. it is the extraction of pretzel's own route, which ends at MSIS and pays the cube.

at 2^64 queries the factor is 2^131, so the last line exceeds one whatever the advantages are. two of its terms are worth separating. κ·a_aux is about 2^-106 at best, so that term passes one near Q = 2^51. the challenge term is 2^-125, so it passes one near Q = 2^61, and it is the size of C that sets it: our 2^131 challenges were sized for the classical Q/|C|, where pretzel takes 2^255 for this reason. a wider challenge raises every norm bound through τ, so this is recorded and nothing is changed.

## not settled

the uniformity of ch above. whether theorem 1 and the measure-and-reprogram step hold for a matrix in normal form as i read them. the cap Z, by hand. that the event's response lies in S at all, which needs the handle to be within its bound, a term the chain already pays, and the signature to be one the encoder can write. the matrix A is expanded from a seed, so handing the solver the auxiliary challenge's matrix means programming that expansion, which the lean chain avoids by taking A as given. the rotation's running time is an expectation and the theorems before it are stated for strict bounds. and the three query-counting terms of `notes/qrom.md` are still the expected forms and not derived.
