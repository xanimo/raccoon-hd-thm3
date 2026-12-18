# raccoon-hd-thm3

a repair of theorem 3 of eprint 2026/380 (lattice hd wallets on raccoon-g), with the parts that are not probability checked in lean. the paper's converted forgery uses a different challenge (p-11/lattice-hd-wallets#2). here the reduction answers the hash of a rerandomized key from the base oracle with the tweak in the message, so the forgery keeps its challenge and the hint moves by a bounded term.

    theorem3-repair.md   the argument, the bound and what it does not settle
    Thm3.lean            the reduction for a fixed oracle and coins
    Round.lean           the rounding of the reference code, per coefficient
    Concrete.lean        vectors over Z_q, the centred norm, the rounding on them
    Poly.lean            Z_q[x]/(x^N+1) acting on them, and the conversion there
    params.py            table 2 at the reference parameters

## build

    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
    lake exe cache get
    lake build

lean 4.37.0 and mathlib `stable`, pinned in `lean-toolchain` and `lake-manifest.json`. the build prints the axioms of each theorem, which are `propext`, `Classical.choice` and `Quot.sound` and no `sorryAx`.

    python3 params.py

## what is checked

`sign_sim`: the simulated signature equals Sign(sk_ρ, μ) on the same coins. `redirect_injective`: the map from the adversary's hash queries to base queries is injective. `fresh` and `forgery_transfers`: the converted forgery was not asked of the base oracle and verifies under the base key with bound B + Δ.

`round_diff`, `round_back`, `centred_min`, `centred_add`, `l2_lift`, `chal_norm`: the bounds that Δ is made of, over the integers for the rounding `(x + 2^(ν−1)) >> ν mod (q >> ν)` with q not a multiple of 2^ν.

    Δ = τ·(‖s'‖ + ‖e'‖) + (3τ·2^νt + 2^(νw+1))·√(Nk)

`raccoon_forgery`: the same conversion in (Z_q[x]/(x^N+1))^k, for any Z_q[x]-linear A and a challenge that is a sum of τ terms ±x^d, with the centred ℓ2 norm and that rounding built and no hypothesis left about the scheme. `X_pow_N`: x^N + 1 acts as 0.

## what is not

the identical-until-bad step and the probability of the two bad events are by hand in the note. nobody else has read any of it.

## at the reference parameters

    q mod 2^nu_w = 17409, q mod 2^nu_t = 17409
    B2,z 1.6016e+14 = 2^47.19, B_MSIS 4.4896e+14, B_MSIS/q 0.798, B_MSIS*sqrt(Nk)/q 38.28
    any key: delta 1.4019e+14, B+delta 3.0035e+14, B_MSIS 7.2933e+14, B_MSIS/q 1.296
    keys with no coefficient that wraps: delta 6.4321e+13, B+delta 2.2448e+14, B_MSIS 5.7760e+14, B_MSIS/q 1.026

with Δ the msis bound exceeds q, so the proof ends at an instance that is not hard. this is about the proof and is not an attack.
