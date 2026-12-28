# theorem 3 of eprint 2026/380: a repair that keeps the challenge

answers the base oracle's hash for a rerandomized key instead of rehashing, so the converted forgery carries the same challenge c* and its hint differs from h* by a bounded term. written against the paper's text of 2026-02-23 and p-11/lattice-hd-wallets#2. not checked by anyone else.

`Thm3.lean` machine-checks, for one fixed base oracle and fixed coins: the simulated signature equals Sign(sk_ρ, μ) on the same coins (`sign_sim`), the map from A's hash queries to base queries is injective (`redir_injective` in `Redir.lean`), the converted forgery is fresh (`fresh_pair`) and it verifies under the base key with the larger bound (`forgery_transfers`). `lake build` passes on lean 4.37.0 with no sorry. `Concrete.lean` and `Poly.lean` build the vectors of (Z_q[x]/(x^N+1))^k with the centred norm and the reference rounding, and `raccoon_forgery` is the conversion there with no hypothesis left about the scheme. `raccoon_residual` is the tighter conversion of "paying for the rounding once", and is the one to use. `Game.lean` proves the identical-until-bad inequality for an adversary given as an interaction tree, `Joined.lean` and `Bad.lean` instantiate it with the scheme and count the bad runs, and `raccoon_reduction_weak` in `Weak.lean` is the reduction as one statement, for chained tweaks of uniform seeds and a key map with at most m seeds to a key. in lean the base message ⟨μ, ρ⟩ is the pair of μ and the key vk_ρ and the base messages are a second finite type, since a pairing with ρ into the game's own finite messages cannot be injective.

## notation

base key vk = (A, t) with t = As + e. for ρ, (s', e') = Sam(ρ), s_ρ = s + s', t_ρ = t + As' + e', vk_ρ = (A, t_ρ). write t̂ = ⌊t⌉_νt and 2^νt·t̂ = t − δ mod q, and likewise 2^νt·t̂_ρ = t_ρ − δ_ρ. rounding is the paper's ⌊x⌉_ν = ⌊x/2^ν⌉ mod ⌊q/2^ν⌋, which is `poly_rshift` in the reference code, and q is not a multiple of 2^ν. so a coefficient of δ is at most 2^(νt−1) in absolute value unless the rounded coefficient wraps to 0 or 1, and at most 3·2^(νt−1) if it does (`round_back`). B is the verification bound of the scheme A attacks, and τ = ‖c‖_1.

the paper's proof names the rerandomized key t and the base key t'. here the base key is t and the rerandomized one is t_ρ.

## the reduction

B plays the base UF-CMA game for vk with random oracle H and signing oracle O, and runs A in the UF-CMA-HRK game of figure 7.

O_rand: B samples ρ as the game does, records vk_ρ and returns ρ.

A's random oracle H_A, on (v, m, w): if v = vk_ρ for a recorded ρ, or v = vk with ρ = ε, return H(vk, ⟨m, ρ⟩, w). otherwise return H(v, m, w). ⟨·,·⟩ is an injective encoding of the pair.

O_sign(μ, ρ) with ρ recorded: B asks O for a signature of ⟨μ, ρ⟩ and gets (c, z, h). it sets w = ⌊Az − 2^νt·c·t̂⌉_νw + h, which is the commitment the signer used, and returns

    z_ρ = z + c·s'
    h_ρ = w − ⌊A·z_ρ − 2^νt·c·t̂_ρ⌉_νw
    c

s' is public since ρ is. this is distributed exactly as Sign(sk_ρ, μ) under H_A: the signer drew r, e'' and w = ⌊Ar + e''⌉, c = H(vk, ⟨μ, ρ⟩, w) = H_A(vk_ρ, μ, w), z_ρ = c·(s + s') + r, and h_ρ is the hint Sign computes from w, z_ρ, c and t̂_ρ.

forgery: A returns (c*, z*, h*), μ*, ρ* with ρ* recorded, μ* never queried under any ρ, and with w* = ⌊A·z* − 2^νt·c*·t̂_ρ*⌉_νw + h*,

    c* = H_A(vk_ρ*, μ*, w*) = H(vk, ⟨μ*, ρ*⟩, w*)   and   ‖(z*, 2^νw·h*)‖ ≤ B.

B outputs the message ⟨μ*, ρ*⟩ and

    z' = z* − c*·s'
    h' = w* − ⌊A·z' − 2^νt·c*·t̂⌉_νw
    c' = c*

the base verifier recomputes ⌊A·z' − 2^νt·c*·t̂⌉_νw + h' = w* and c* = H(vk, ⟨μ*, ρ*⟩, w*), so the hash check passes. ⟨μ*, ρ*⟩ was not asked of O, since B asks O only for ⟨μ, ρ⟩ with μ queried by A.

## the norm

let X = A·z* − 2^νt·c*·t̂_ρ* and X' = A·z' − 2^νt·c*·t̂. then

    X − X' = c*·A·s' − c*·(t_ρ* − δ_ρ*) + c*·(t − δ)
           = c*·A·s' − c*·(A·s' + e') + c*·(δ_ρ* − δ)
           = c*·(δ_ρ* − δ − e')

and h' − h* = ⌊X⌉_νw − ⌊X'⌉_νw mod ⌊q/2^νw⌋. per coefficient, 2^νw times the centred value of that difference is within 2^(νw+1) of the centred value of X − X' mod q (`round_diff`), which is the constant of the paper's appendix C.1, so by `l2_lift`

    ‖2^νw·(h' − h*)‖_2 ≤ ‖c*·e'‖_2 + ‖c*·(δ_ρ* − δ)‖_2 + 2^(νw+1)·√(Nk)
                       ≤ ‖c*·e'‖_2 + 3τ·2^νt·√(Nk) + 2^(νw+1)·√(Nk).

the 3 is 1 when no coefficient of t̂ or t̂_ρ* wraps. ‖c·x‖_2 ≤ τ·‖x‖_2 since c is a sum of τ signed powers of x, and each of those permutes coefficients up to sign (`chal_norm`).

with z' − z* = −c*·s' and the norm of a pair at most the sum of the norms of its halves,

    ‖(z', 2^νw·h')‖_2 ≤ B + ‖c*·s'‖_2 + ‖c*·e'‖_2 + ‖c*·(δ_ρ* − δ)‖_2 + 2^(νw+1)·√(Nk)
                      ≤ B + τ·(‖s'‖_2 + ‖e'‖_2) + (3τ·2^νt + 2^(νw+1))·√(Nk).

this is `forgery_transfers`, with κ = 2^(νw+1)·√(Nk). (s', e') comes from the truncated sampler, so ‖s'‖_2 + ‖e'‖_2 ≤ t_2·σ_t·(√(Nℓ) + √(Nk)) for one step, and √n times that at most for a chain of n. call everything after B on the last line Δ.

so the forgery B outputs verifies under the base scheme with bound B + Δ, not B. the paper's sentence "since B2,z is computed to accommodate n + 1 rerandomizations, z' is still bounded by B2,z" does not hold for a forgery: z* is the adversary's and may sit at the bound, and subtracting c*·s' can lengthen it. the statement that follows from this reduction is

    Raccoon-G with verification bound B + Δ is UF-CMA  ⇒  Raccoon-G with RandPK and bound B is UF-CMA-HRK,

which moves Δ into B_ST-MSIS in table 2.

## the model

`Thm3.lean` takes the scheme as hypotheses on abstract groups. an earlier version of it scaled a hint by 2^νw with an additive map, which needs q = 2^νw·q_w. q is an odd prime in the reference code and q mod 2^νw is 17409, so that assumption was false and is gone. what the hypotheses are now, checked against raccoon_primitives.py and thrc_core.py:

- `hrnd`, a difference of two roundings is within κ of the difference of what was rounded, in the norm of 2^νw·h. `round_diff` gives a representative of the difference mod q_w within 2^(νw+1) per coefficient for `poly_rshift`, `centred_min` says the centred value the verifier takes is no longer, and `l2_lift` gives κ = 2^(νw+1)·√(Nk).
- `hth` and `hthρ`, 2^νt·t̂ = t − δ. the signer and verifier compute t̂ inline with `vec_rshift(t, nu_t, q_t)` and scale with `vec_lshift`, and `round_back` bounds δ.
- `N` is a group seminorm on (z, h). it is the ℓ2 norm of centred values mod q and mod q_w, with h centred mod q_w before `_check_bounds`, and `centred_add` is its triangle inequality per coefficient.
- `sign` and `verify` are figure 9, and the code follows them. the code hashes μ = H(H(vk) ‖ msg) and not vk itself, so the hash of the model is that composition and two keys with one H(vk) are not told apart.

`Concrete.lean` proves these for coefficient vectors over Z_q (`rndV_diff`, `rnd1_back`, `nrmSemi`, `pairSemi`). `Poly.lean` lets Z_q[x] act with x as the negacyclic shift, proves x^N + 1 acts as 0 (`X_pow_N`), that 2^νt acts on coefficients and that ±x^d keeps the norm, so a challenge that is a sum of τ terms ±x^d lengthens by at most τ (`chal_poly`). `raccoon_forgery` puts them together: for any Z_q[x]-linear A, a forgery that verifies under t_ρ with bound B converts to one that verifies under t with bound B + τ‖s'‖ + τ‖e'‖ + (3τ·2^νt + 2^(νw+1))·√(kN). its hypotheses are 2·mid = 2^νt, 2·2^νt ≤ q, the form of the challenge, t_ρ = t + A·s' + e' and the redirection of the hash.

## paying for the rounding once

the conversion above makes a base signature, and the base proof then turns a signature into a short vector for SelfTargetMSIS. each step pays for rounding, the key's three times over. the short vector can be taken from A's forgery directly. with w* the commitment the verifier rebuilds, z' = z* − c*·s', and u = 2^νw·w* − (A·z' − c*·t),

    A·z' + u − c*·t = 2^νw·w*   and   c* = H(vk, ⟨μ*, ρ*⟩, w*),

and since 2^νw·w* = X + g with g within 2^νw·|h*| + 2^(νw−1) + 2·(q mod 2^νw) per coefficient (`up_rnd1`), and A·z' − c*·t = X − c*·δ_ρ* + c*·e',

    u = g − c*·e' + c*·δ_ρ*
    ‖(z', u)‖_2 ≤ B + τ‖s'‖_2 + τ‖e'‖_2 + (τ·(2^(νt−1) + q mod 2^νt) + 2^(νw−1) + 2·(q mod 2^νw))·√(Nk).

this is `raccoon_residual`, proved in (Z_q[x]/(x^N+1))^k with the reference rounding. δ of the base key does not appear, since the relation uses t and not t̂. (z', u, c*) is what the last step of the base proof extracts from a forgery, so the statement becomes

    Raccoon-G is unforgeable when a forgery is checked by this relation with bound B*  ⇒  Raccoon-G with RandPK and bound B is UF-CMA-HRK,

with B* the right side above. the base proof's hybrids change how signatures are made and not how a forgery is checked, so they apply to the relation as they do to Verify. that reading of [DKM+ 24] appendix C is from this paper's account of it and not from its text.

## at the parameters of the reference code

`params.py` evaluates the bounds at the parameters of thrc_core.py (N 256, k = ℓ = 9, νt 35, νw 38, τ 23, σt 2^7, σw 2^40, n 1000) with a core-SVP estimate of the MSIS instance [A | I | t] at B_MSIS = 2·B_ST-MSIS:

    q 562949953438721 (49.00 bits), q mod 2^nu_w 17409, q mod 2^nu_t 17409
    B2,z 1.6016e+14, tau(|s'|+|e'|) 1.148e+07
      table 2, no rerandomized key     B_ST-MSIS 2.2448e+14  B_MSIS 4.4896e+14  B_MSIS/q 0.798  block 455, 133 bits
      forgery_transfers then table 2   B_ST-MSIS 3.6467e+14  B_MSIS 7.2933e+14  B_MSIS/q 1.296  not hard: B_MSIS >= q
      raccoon_residual                 B_ST-MSIS 1.8572e+14  B_MSIS 3.7144e+14  B_MSIS/q 0.660  block 462, 135 bits

q is odd, so q is not 2^νw·q_w. going through a base signature ends at B_MSIS above q, where (q, 0, ..., 0) is a solution. going to the short vector directly ends below the bound table 2 gives for the base scheme with no rerandomized key, since table 2 charges τ·2^νt + 2^(νw+1) per coefficient for rounding where τ·(2^(νt−1) + 17409) + 2^(νw−1) + 34818 is enough. rerandomizing costs τ(‖s'‖ + ‖e'‖) which is 1.1e7 in 1.9e14.

table 2's last row, q > B_MSIS·√(Nk)·ω(log(Nk)), holds for none of the three: B_MSIS·√(Nk) is 32 to 62 times q. that row is a sufficient condition of the worst-case reduction and the base scheme at these parameters does not meet it either.

`params.py search` varies νt and νw with the rest fixed. B_MSIS stays below q for νt ≤ 35 with νw ≤ 38, and for νt ≤ 33 with νw ≤ 40. the estimate is the textbook one and not the lattice estimator, and MLWE and Hint-MLWE are not estimated.

## what the simulation loses

fix the base oracle H, the coins of the base signer and the ρ that O_rand will return. let S be the final set of recorded ρ with ε, and φ the map that sends (vk_ρ, m, w) to (vk, ⟨m, ρ⟩, w) for ρ in S and fixes every other query. call the run good if

1. no two ρ in S give the same vk_ρ, and
2. A never queries H_A at a first argument vk_ρ before O_rand has returned that ρ.

in a good run every answer of H_A is H∘φ at the query, since by 2 the recorded set at the time of a query decides the same branch as S does. by 1 φ is injective (`redir_injective`), so H∘φ is a uniform function when H is, and it is independent of the ρ. every signature A receives is Sign(sk_ρ, μ) under H∘φ on the base signer's coins (`sign_sim`), and those coins are distributed as Sign's. so A's view in a good run is its view in the UF-CMA-HRK game with oracle H∘φ, and when A wins there B's output verifies and is fresh (`forgery_transfers`, `fresh_pair`).

a run fails 1 with probability at most (Q_ρ+1)²/2·2^(−H∞), where H∞ is the min-entropy of RandPK(vk, ρ) over ρ. it fails 2 with probability at most Q_H·Q_ρ·2^(−H∞): each ρ is drawn after the queries that precede it and independently of them, so it lands on a given earlier first argument with probability at most 2^(−H∞).

advantage: ε_HRK(B) ≤ ε_UF-CMA(B + Δ) + (Q_H·Q_ρ + (Q_ρ+1)²/2)·2^(−H∞).

`Game.lean` has the step from good runs to the inequality. the adversary is a tree that stops, asks the hash, asks for a tweak or asks for a signature. a call for a tweak names a handle it holds, and the child is that parent with the next fresh tweak added. `ident` proves by induction on the tree that the reduction's run with base oracle H is the real game's run with oracle H∘φ, unless a hash query is redirected differently when it is made than at the end or more tweaks are asked for than φ covers. `until_bad` counts over the oracle and the rest of the randomness:

    #{real game won} ≤ #{reduction's transcript wins under H∘φ} + #{bad run} + #{φ not injective} + #{signers differ}

using that G ↦ G∘φ⁻¹ is a bijection of oracles when φ is injective. the last set was missing from the first version of this note: when two tweaks give one key the lookup returns one of them, and the reduction's signature for the other is not Sign(sk_ρ, μ) under H∘φ.

`Joined.lean` builds that game from the scheme. a query at the base key carries an identity tweak ρ0, which makes φ injective at every step (`scheme_redirect_injective`) and removes the third set. `Hit.lean` fixes the oracle, keys and coins, reads the adversary as a tree over the seeds alone that at each call for a tweak names the seeds whose child would get a key asked of the hash earlier, the base key or the key of an earlier handle, and `hit_count` counts the runs where the next seed is one of them with `avoid_count` of `Count.lean`. a bad run is one of those (`bad_hitRun` in `Weak.lean`).

`raccoon_reduction_weak` in `Weak.lean` composes it with `raccoon_residual` and `fresh_pair` over Z_q[x]/(x^N+1), without the three hypotheses: the win on the right becomes ⟨μ, ρ⟩ not asked of the base signer and (z', u) for the base key and base oracle within the bound of "paying for the rounding once", with ‖s'‖ and ‖e'‖ replaced by bounds bs and be on the whole tweak of ρ0 and of every issued handle. tweaks are g of uniform seeds in a finite S, m bounds the seeds whose tweak gives one key under any one parent (so m/|S| ≥ 2^(−H∞) of the key, and it also covers two tweaks with one key), and nothing bounds s' and e':

    Pr[real game won] ≤ Pr[short vector] + Pr[an issued handle has ‖s'‖ > bs or ‖e'‖ > be] + 3·(Q_H + Q_ρ + 1)·m·Q_ρ/|S|

the collision term is three counts of one size, for the bad runs, the colliding runs of the real game and the colliding runs of the reduction, and each has Q_H in it since the keys a fresh tweak must miss depend on the parent the adversary names.

in the statements above the adversary is one tree for every ω', and ω' holds the key. `raccoon_reduction_keyed` and `prog_real_le_keyed` in `Keyed.lean` are the same bounds for an adversary that depends on ω', by applying each theorem on the fibres of ω' and adding the counts.

`Msis.lean` has the step after the residual. `rverify_iff_stmsis`: the short vector is a SelfTargetMSIS solution for [A | I | −t]. `fork_msis`: two solutions with one commitment and different challenges give (z, u, c) with A·z + u − c·t = 0, c ≠ 0 and ‖(z, u)‖ within twice the bound. `fork_one` and `fork_family`: the forking lemma as a count over prefix, answer and suffix, which is frk ≥ acc·(acc/Q_H − 1/|C|) over the Q_H places a fork can be. `Fork.lean` applies it to an algorithm that only asks the hash, with the i-th query answered by the i-th of Q_H uniform answers: `fork_index` is frk ≥ acc·(acc/Q_H − 1/|C|) with the answer at the winning query redrawn, and `fork_pair_msis` says a forking pair asked the same query there and so gives the MSIS solution of `fork_msis`. `lazy_count` in `Lazy.lean` moves such an algorithm from a function oracle to that list of answers when it asks no query twice. `prog_real_le` in `Prog.lean` is the base proof's programming step: each signature's challenge moves to a dummy hash point that no earlier query reaches, at a loss of Q_H·Q_s·m/|Coin| for coins with at most m to a commitment. not in lean: the hops after it that rest on Hint-MLWE and MLWE, the Hint-MLWE problem as a game of its own (`hd_le_msis` in `Whole.lean` is one bound from the hd game to the forking extractor's msis solution for a uniform key, Pr[hd won] ≤ Q/|C| + √(Q·Pr[extractor solves msis]) + (Pr[gameEv at t] − Pr[gameEv at a uniform key]) + the counted loss terms, with the Hint-MLWE step as that difference of one event between two instances of one game, signed from a hint oracle; `baseSg_hint` in `Hint.lean` shows a signature is a function of the key and the hint (c, c·s + r, c·e + e₂), and `fork_count_prob` gives Pr[win] ≤ q/|C| + √(q·Pr[extractor solves msis])), one statement that carries the bound from the hd game through the forking count (`short_acc` in `Inst.lean` bounds the programmed game's short-vector runs by the winning runs of an algorithm `fork_count` applies to, for any key and signer, `acc_bridge` in `Bridge.lean` bounds the runs whose end is a short vector under the oracle by the runs that win at a query in the sense `fork_count` counts, `asked_count` in `Asked.lean` turns a property of the run's end and the oracle at the forgery's point into a win at a query, `fork_count` in `Forked.lean` is the forking side as one inequality, acc² ≤ q·(ext + acc/|C|) with ext the fraction of (run, redrawn answer) for which the difference of the two runs' outputs is an msis solution, `hd_le_prog` in `Final.lean` carries it as far as the programmed base game: Pr[hd game won] ≤ Pr[short vector in the programmed base game] + Q_H·Q_s·mc/|Coin| + Pr[an issued tweak is large] + 3·(Q_H + Q_ρ + 1)·m·Q_ρ/|S|, `short_le_prog` in `Chain.lean` bounds the hd theorem's short-vector runs by the programmed game plus Q_H·Q_s·m/|Coin|, `link_count` in `Link.lean` turns the hd theorem's short-vector runs into runs of the base game against the reduction as an adversary, `comp_count` in `Comp.lean` turns the programmed game into a hash-only algorithm on q + N uniform answers, the form the forking count takes), and MSIS for [A | I | −t] with t a key is the base proof's assumption.

`Pre.lean` and `Hmlwe.lean` restate the Hint-MLWE term with the signer's challenges sampled by the challenger: `runS_count` shows the programmed game has the same distribution when signature i takes its challenge from a list of uniform values and programs the oracle with it, and `hd_le_hmlwe` is the bound with the term as Pr[gameEvS at t] − Pr[gameEvS at a uniform key], where `gameEvS` is computed from the key, the samples (c_i, c_i·sk + r_i, c_i·e0 + e₂_i), the tweaks and the adversary's randomness.

`Asm.lean` has `hd_final` for tweaks that are functions of ρ alone: the Hint-MLWE term is the advantage of `distD`, which takes the key, the samples, an oracle and the seeds and no secret, Pr[forkExt] is replaced by the probability that the extractor `extU` outputs (c, z, y) with A z + y − c·u = 0, c ≠ 0 and norm within twice the bound at a uniform key u, and the tweak term is n times the probability that one seed's tweak is large. a handle's tweak is its parent's plus a fresh one and only the account and handles below level D have children, so the norm bound has τ·D·bs + τ·D·be for bs and be bounds on a fresh tweak. `tail.py` puts that probability at 2^-109.8 for s' and 2^-137.3 for e' with table 2's factor e^(1/4), numerically.

## what this does not settle

- figure 9's Sign has no norm check. if the base signer rejects on a bound, O's output is conditioned on it and the signing simulation is statistically close and not exact.
- figure 7 writes sk' := RandSK(sk', ρ). the reduction above reads it as one step from the base key. a chain of steps needs ρ to stand for the path and (s', e') for the sum, which is where √n enters Δ.
- H∞(RandPK(vk, ρ)) is not computed here. t_ρ − t = As' + e' with e' a discrete Gaussian of width σ_t, so it is at least the min-entropy of e'.
- the other three points of issue 2 (corollary 2's rényi bound, the σ_w·√n in C.2 hybrid 2, the depth limits in the repo) are untouched.
