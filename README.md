# raccoon-hd-thm3

a repair of theorem 3 of eprint 2026/380 (lattice hd wallets on raccoon-g), with the parts that are not probability checked in lean. the paper's converted forgery uses a different challenge (p-11/lattice-hd-wallets#2). here the reduction answers the hash of a rerandomized key from the base oracle with the tweak in the message, so the forgery keeps its challenge and the hint moves by a bounded term.

    theorem3-repair.md   the argument, the bound and what it does not settle
    Thm3.lean            the reduction for a fixed oracle and coins
    Round.lean           the rounding of the reference code, per coefficient
    Concrete.lean        vectors over Z_q, the centred norm, the rounding on them
    Poly.lean            Z_q[x]/(x^N+1) acting on them, and the conversion there
    Game.lean            the adversary as a tree, and identical-until-bad
    params.py            table 2 at the reference parameters

## build

    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
    lake exe cache get
    lake build

lean 4.37.0 and mathlib `stable`, pinned in `lean-toolchain` and `lake-manifest.json`. the build prints the axioms of each theorem, which are `propext`, `Classical.choice` and `Quot.sound` and no `sorryAx`.

    python3 params.py

## what is checked

`sign_sim`: the simulated signature equals Sign(sk_ρ, μ) on the same coins. `redirect_injective`: the map from the adversary's hash queries to base queries is injective. `fresh` and `forgery_transfers`: the converted forgery was not asked of the base oracle and verifies under the base key with bound B + Δ.

`ident`: the reduction's run with base oracle H is the real game's run with oracle H∘φ unless the run is bad. `until_bad`: real wins ≤ reduction wins + bad runs + runs where φ is not injective, counted over the oracle and the other randomness.

`round_diff`, `round_back`, `centred_min`, `centred_add`, `l2_lift`, `chal_norm`: the bounds that Δ is made of, over the integers for the rounding `(x + 2^(ν−1)) >> ν mod (q >> ν)` with q not a multiple of 2^ν.

    Δ = τ·(‖s'‖ + ‖e'‖) + (3τ·2^νt + 2^(νw+1))·√(Nk)

`raccoon_forgery`: the same conversion in (Z_q[x]/(x^N+1))^k, for any Z_q[x]-linear A and a challenge that is a sum of τ terms ±x^d, with the centred ℓ2 norm and that rounding built and no hypothesis left about the scheme. `X_pow_N`: x^N + 1 acts as 0.

## what is not

the probability of the two bad events (a hash query at a key not yet issued, two tweaks on one key) is by hand in the note. `Game.lean` is over an abstract `Sys` and is not instantiated with the scheme of `Poly.lean`, so there is no single statement from the game to the short vector. the base proof's own steps, from the relation to SelfTargetMSIS and MSIS, are not here. nobody else has read any of it.

## the bound

`raccoon_residual`: a forgery under the rerandomized key gives z' and u with A·z' + u − c·t = 2^νw·w and c the hash of w under the base key, and

    ‖(z', u)‖ ≤ B + τ‖s'‖ + τ‖e'‖ + (τ·(2^(νt−1) + q mod 2^νt) + 2^(νw−1) + 2·(q mod 2^νw))·√(Nk)

which is the vector the base proof hands to SelfTargetMSIS. `raccoon_forgery` goes through a base signature and pays for rounding again, which at the reference parameters puts the MSIS bound above q.

## at the reference parameters

    $ python3 params.py
    q 562949953438721 (49.00 bits), q mod 2^nu_w 17409, q mod 2^nu_t 17409
    B2,z 1.6016e+14, tau(|s'|+|e'|) 1.148e+07
      table 2, no rerandomized key     B_ST-MSIS 2.2448e+14  B_MSIS 4.4896e+14  B_MSIS/q 0.798  block 455, 133 bits
      forgery_transfers then table 2   B_ST-MSIS 3.6467e+14  B_MSIS 7.2933e+14  B_MSIS/q 1.296  not hard: B_MSIS >= q
      raccoon_residual                 B_ST-MSIS 1.8572e+14  B_MSIS 3.7144e+14  B_MSIS/q 0.660  block 462, 135 bits

the estimate is core-SVP by the textbook formula and not the lattice estimator. `python3 params.py search` varies νt and νw.
