# theorem 3 of eprint 2026/380: a repair that keeps the challenge

answers the base oracle's hash for a rerandomized key instead of rehashing, so the converted forgery carries the same challenge c* and its hint differs from h* by a bounded term. written against the paper's text of 2026-02-23 and p-11/lattice-hd-wallets#2. not checked by anyone else.

`Thm3.lean` machine-checks, for one fixed base oracle and fixed coins: the simulated signature equals Sign(sk_ρ, μ) on the same coins (`sign_sim`), the map from A's hash queries to base queries is injective (`redirect_injective`), the converted forgery is fresh (`fresh`) and it verifies under the base key with the larger bound (`forgery_transfers`). `lake build` passes on lean 4.37.0 with no sorry. the probability argument under "what the simulation loses" is by hand.

## notation

base key vk = (A, t) with t = As + e. for ρ, (s', e') = Sam(ρ), s_ρ = s + s', t_ρ = t + As' + e', vk_ρ = (A, t_ρ). write t̂ = ⌊t⌉_νt and 2^νt·t̂ = t − δ, and likewise 2^νt·t̂_ρ = t_ρ − δ_ρ, where every coefficient of δ and δ_ρ is at most 2^(νt−1) in absolute value. B is the verification bound of the scheme A attacks, and τ = ‖c‖_1.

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

and h' − h* = ⌊X⌉_νw − ⌊X'⌉_νw. each rounding moves a coefficient by at most 2^(νw−1) before scaling, so

    ‖2^νw·(h' − h*)‖_2 ≤ ‖c*·e'‖_2 + ‖c*·(δ_ρ* − δ)‖_2 + 2^νw·√(Nk)
                       ≤ ‖c*·e'‖_2 + τ·2^νt·√(Nk) + 2^νw·√(Nk).

with z' − z* = −c*·s' and the norm of a pair at most the sum of the norms of its halves,

    ‖(z', 2^νw·h')‖_2 ≤ B + ‖c*·s'‖_2 + ‖c*·e'‖_2 + ‖c*·(δ_ρ* − δ)‖_2 + 2^νw·√(Nk)
                      ≤ B + τ·(‖s'‖_2 + ‖e'‖_2) + (τ·2^νt + 2^νw)·√(Nk).

this is `forgery_transfers`, with κ for the rounding term. (s', e') comes from the truncated sampler, so ‖s'‖_2 + ‖e'‖_2 ≤ t_2·σ_t·(√(Nℓ) + √(Nk)) for one step, and √n times that at most for a chain of n. call everything after B on the last line Δ.

so the forgery B outputs verifies under the base scheme with bound B + Δ, not B. the paper's sentence "since B2,z is computed to accommodate n + 1 rerandomizations, z' is still bounded by B2,z" does not hold for a forgery: z* is the adversary's and may sit at the bound, and subtracting c*·s' can lengthen it. the statement that follows from this reduction is

    Raccoon-G with verification bound B + Δ is UF-CMA  ⇒  Raccoon-G with RandPK and bound B is UF-CMA-HRK,

which moves Δ into B_ST-MSIS in table 2.

## what the simulation loses

fix the base oracle H, the coins of the base signer and the ρ that O_rand will return. let S be the final set of recorded ρ with ε, and φ the map that sends (vk_ρ, m, w) to (vk, ⟨m, ρ⟩, w) for ρ in S and fixes every other query. call the run good if

1. no two ρ in S give the same vk_ρ, and
2. A never queries H_A at a first argument vk_ρ before O_rand has returned that ρ.

in a good run every answer of H_A is H∘φ at the query, since by 2 the recorded set at the time of a query decides the same branch as S does. by 1 φ is injective (`redirect_injective`), so H∘φ is a uniform function when H is, and it is independent of the ρ. every signature A receives is Sign(sk_ρ, μ) under H∘φ on the base signer's coins (`sign_sim`), and those coins are distributed as Sign's. so A's view in a good run is its view in the UF-CMA-HRK game with oracle H∘φ, and when A wins there B's output verifies and is fresh (`forgery_transfers`, `fresh`).

a run fails 1 with probability at most (Q_ρ+1)²/2·2^(−H∞), where H∞ is the min-entropy of RandPK(vk, ρ) over ρ. it fails 2 with probability at most Q_H·Q_ρ·2^(−H∞): each ρ is drawn after the queries that precede it and independently of them, so it lands on a given earlier first argument with probability at most 2^(−H∞).

advantage: ε_HRK(B) ≤ ε_UF-CMA(B + Δ) + (Q_H·Q_ρ + (Q_ρ+1)²/2)·2^(−H∞).

the step from "the view is the same in good runs" to the inequality is the usual identical-until-bad argument and is not in lean.

## what this does not settle

- figure 9's Sign has no norm check. if the base signer rejects on a bound, O's output is conditioned on it and the signing simulation is statistically close and not exact.
- figure 7 writes sk' := RandSK(sk', ρ). the reduction above reads it as one step from the base key. a chain of steps needs ρ to stand for the path and (s', e') for the sum, which is where √n enters Δ.
- H∞(RandPK(vk, ρ)) is not computed here. t_ρ − t = As' + e' with e' a discrete Gaussian of width σ_t, so it is at least the min-entropy of e'.
- whether the parameters of table 2 still satisfy q > B_MSIS·√(Nk)·ω(log(Nk)) with Δ added is not checked.
- the other three points of issue 2 (corollary 2's rényi bound, the σ_w·√n in C.2 hybrid 2, the depth limits in the repo) are untouched.
