# raccoon-hd-thm3

a repair of theorem 3 of eprint 2026/380 (lattice hd wallets on raccoon-g), with the parts that are not probability checked in lean. the paper's converted forgery uses a different challenge (p-11/lattice-hd-wallets#2). here the reduction answers the hash of a rerandomized key from the base oracle with the tweak in the message, so the forgery keeps its challenge and the hint moves by a bounded term.

status: `henc` is now plain injectivity of a pairing `enc : Msg → Option M → MsgB` of a game message and an optional key into a base message. the base messages are a second finite type, `enc m none` is the game message as a base message and `enc m (some v)` is the pair of m and the key v. the signer of the game signs `enc μ none`, the reduction asks the base signer for `enc μ (some (pk ρ))` and `redir` of `Redir.lean` swaps the two queries, so it is its own inverse (`redir_involutive`). `Msg × Option M` with `Prod.mk` meets `henc` with finitely many base messages (`enc_model`). before this `henc` paired a message and a handle into a message with the messages finite, which left room for one handle or for no message, and until the handles were allowed to be infinite the statements also took `[Fintype Rho]` with `hlvl`, so every statement from `hd_final` to `hd_all_retry` held of nothing. `HandleModel.lean` is a model of the handle hypotheses and `Tpow2.lean` proves the arithmetic side conditions at the tpow2 set. `Model.lean` applies `hd_all_retry` to one instance, so its hypotheses hold together: two messages, two seeds, two challenges and infinitely many handles over Z_5[x]/(x^2+1), with rounding to the nearest integer as the sampler. that instance has one mask pair and one tweak pair, both in the error part, the identity as the matrix and an adversary that asks one signature. its secret is non-zero and the retry has one further attempt. the secret parts of masks and tweaks are 0 and every signature is accepted, so it says nothing about hypotheses that only bind when those are present. the sampler costs 2·2^-74 once, on the Hint-MLWE difference. under the square root and on the chance of one commitment an ideal chance x is taken as x + 2^-73·√x, so those terms have no floor. before this 2^-74 was added in both places and the right-hand side was at least 2^-27 at 2^20 signatures.

the lean files are under `lean/` and the notes under `notes/`. the code and the parameter sets are at the root.

    theorem3-repair.md   the argument, the bound and what it does not settle
    Thm3.lean            the reduction for a fixed oracle and coins
    Redir.lean           the swap of a query at a known key with the paired query at the base key
    Model.lean           one instance of every hypothesis of hd_all_retry
    ModelWalk.lean       the same instance for hd_kdf_walk
    ModelRest.lean       and for hd_kdf_hard, hd_ckd_loop, hd_ckd_any and hd_final
    ModelTpow2.lean      hd_all_retry at the numbers of tpow2, with stand-ins for its objects
    ModelFull.lean       that each model is its statement's conclusion and not a function
    ChiSharp.lean        the sampler distance on an event scaled by the root of its ideal chance
    DrawSharp.lean       that distance for uniform draws mixed with other randomness
    SeedA.lean           the chance with a master's seedA drawn beside the secret, as a mean over seedA
    St.lean              the chain without forking, which ends at a SelfTargetMSIS solution
    Two.lean             two accepted responses on one commitment give an MSIS solution, no rewinding
    Cap.lean             a response rewritten to the base key is in the valid set of the hybrid note
    Round.lean           the rounding of the reference code, per coefficient
    Concrete.lean        vectors over Z_q, the centred norm, the rounding on them
    Poly.lean            Z_q[x]/(x^N+1) acting on them, and the conversion there
    Game.lean            the adversary as a tree, tweaks that chain, and identical-until-bad
    Flat.lean            the same game with one parent, which the programming step uses
    Count.lean           birthday and guessing bounds for uniform tuples
    Joined.lean          the game's system built from the scheme
    Bad.lean             bounds on what an adversary asks
    Hit.lean             the runs where a fresh tweak lands on a key it should miss, counted
    Win.lean             the reduction's win converts to a base forgery, over any module
    End.lean             the same in Z_q[x]/(x^N+1), giving the short vector
    Weak.lean            the reduction for any tweak distribution, key map and tweak size
    Msis.lean            the short vector as SelfTargetMSIS, two forks as MSIS, forking counted
    Fork.lean            forking for an algorithm that only asks the hash, and a fork as MSIS
    Lazy.lean            a function oracle against a list of answers, for that algorithm
    Prog.lean            programming the oracle for the base signer
    Comp.lean            the programmed game as a hash-only algorithm
    Keyed.lean           the counted theorems for an adversary that is given the key
    Link.lean            the hd reduction as an adversary against the base signer
    Chain.lean           short-vector runs of the hd theorem against the programmed game
    Final.lean           the hd game against the programmed base game, one inequality
    Forked.lean          the forking count down to msis, one inequality
    Asked.lean           an algorithm that asks the point its output depends on
    Bridge.lean          from a property of the run's end to the wins the forking count takes
    Inst.lean            the programmed game in the terms of the forking count
    Hint.lean            signatures from hints, and the forking bound solved for acc
    Hop.lean             the programmed game with a commitment that may depend on the challenge
    Top.lean             the hd game against the hint-form game in one inequality
    CompH.lean           the hint-form game as a hash-only algorithm
    ForkG.lean           the forking count with a hash point taken from the run's output
    Ann.lean             the forking count for the hint-form game
    Tab.lean             the forgery's hash point on the table of issued commitments
    Uni.lean             the hint-form game's event at any key in the terms of the forking count
    Whole.lean           the hd game to msis in one bound, with the Hint-MLWE step as a term
    Pre.lean             the signer's challenges sampled in advance
    Hmlwe.lean           the Hint-MLWE term on samples with challenges the challenger picks
    Asm.lean             public tweaks, the msis solver as a function, the tail as n times one tweak
    Tail.lean            the norm of independent sub-gaussian coordinates, the proxy after rounding
    Ext.lean             the extractor with two runs of the adversary
    Ckd.lean             derivation by path as a game, and the bound for it
    params.py            table 2 at the reference parameters
    estimate.py          core-svp estimates and a parameter search at a cap on signatures
    toy.py               a toy signer at the 2^20 candidate, to test it
    verify.cpp           a verifier from bytes, checked against toy.py's vectors
    params.h vectors.txt written by `toy.py emit`
    tight/               the same two files for the tight set
    proved/              the same for the tight set at the bound and padding tailbound.md proves
    margin/              the same for table 2's bound with room for the estimator's bdd attack
    pow2/                the margin set with widths ctgauss samples
    tpow2/               the tight bound on those widths, the set to work from
    ctgauss/             xanimo/ctgauss, branch wide-inputs at 9a0efab
    sign.cpp             a signer in integers with constant-time sampling
    cdt.py cdt.h         its 128-bit tables
    test_sign.py         its output against toy.py
    ckd.md               derivation by path: hardened nodes and chains of non-hardened children
    ckd.py               it again apart from sign.cpp, to check `sign hd` and `sign pub`
    capcost.py           the msis bound and the sizes at lower depth caps
    tailbound.md         the chance an honest signature fails the norm check or the padding
    tailbound.py         the numbers in it
    bench.cpp            the node's verifiers against ecdsa, for the comparison below
    tail.py              norm and length of honest signatures at depth 1000
    tail.py              chernoff bound on the norm of a tweak
    polar_dist.py        the polar formula on a small grid against a rounded gaussian
    sampler-distance.md  a bound on that distance for 128-bit inputs
    qrom.md              the chain without forking against a quantum adversary, by hand
    selftarget.md        what discharging the self-target assumption would cost at our numbers
    hybrid.md            the quantum chain down to MLWE, by three published theorems, by hand but for the valid set
    selftarget.py        the fourier loss of 2026/3637 against the auxiliary mlwe it targets
    secant.py            pretzel's secant sum, its closed form and the auxiliary noise it wants
    sampler_consts.py    its constants
    binsec/              binsec/rel harness for the signer's arithmetic, and its results
    upstream/            the lattice estimator's input, script and output

## build

    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
    lake exe cache get
    lake build

lean 4.37.0 and mathlib `stable`, pinned in `lean-toolchain` and `lake-manifest.json`. the build prints the axioms of each theorem, which are `propext`, `Classical.choice` and `Quot.sound` and no `sorryAx`.

    python3 params.py

## what is checked

`sign_sim`: the simulated signature equals Sign(sk_ρ, μ) on the same coins. `redir_injective` in `Redir.lean`: the map from the adversary's hash queries to base queries is injective. `fresh_pair` and `forgery_transfers`: the converted forgery was not asked of the base oracle and verifies under the base key with bound B + Δ.

`ident`: the reduction's run with base oracle H is the real game's run with oracle H∘φ unless the run is bad. `until_bad`: real wins ≤ reduction wins + bad runs + runs where φ is not injective, counted over the oracle and the other randomness.

`round_diff`, `round_back`, `centred_min`, `centred_add`, `l2_lift`, `chal_norm`: the bounds that Δ is made of, over the integers for the rounding `(x + 2^(ν−1)) >> ν mod (q >> ν)` with q not a multiple of 2^ν.

    Δ = τ·(‖s'‖ + ‖e'‖) + (3τ·2^νt + 2^(νw+1))·√(Nk)

`raccoon_forgery`: the same conversion in (Z_q[x]/(x^N+1))^k, for any Z_q[x]-linear A and a challenge that is a sum of τ terms ±x^d, with the centred ℓ2 norm and that rounding built and no hypothesis left about the scheme. `X_pow_N`: x^N + 1 acts as 0.

## what is not

`Count.lean` proves the counts behind the two bad events for uniform tuples: `birthday` (not injective, at most C(n,2)/|α|), `guess` (one coordinate in a set fixed beforehand, at most |S|/|α|) and `adaptive_guess` (a guesser that is shown each value before it names more, and names q elements along any path, hits one of the m values still to come on at most q·m/|α| of them). they are not joined to `Game.lean`: mapping its adversary and `bad` onto a `Guesser`, with the signer's answers and the oracle in the view, is by hand in the note, and the tweaks are taken uniform where the note needs only min-entropy. in `Game.lean` a call for a tweak names a handle the adversary holds, and the child is `step` of that parent and the next fresh tweak, with `ok` saying which parents are allowed. `Joined.lean` builds the game's `Sys` from `sign` and `conv` of `Thm3.lean` and `redir` of `Redir.lean`, with a query at the base key carrying an identity tweak ρ0, and proves `scheme_until_bad`: real wins ≤ reduction wins + bad runs + runs that end with two handles, or one and ρ0, on one key. the redirection is injective at every step (`scheme_redirect_injective`) and the signers agree outside the last set by `sign_sim_redir`. `scheme_bad_query` says a run is bad only through a hash query at a key that a tweak not yet issued gives. `Hit.lean` counts the runs in which a child gets a key that was asked of the hash earlier, the base key or the key of an earlier handle: `toA` reads the adversary as an avoider of seeds, and `hit_count` bounds those runs by (q + N + 1)·m·N/|S| of the N-tuples of uniform seeds, for q hash queries and at most m seeds to a key under any one parent. a bad run is such a hit (`bad_hitRun` in `Weak.lean`). `win_transfers` and `raccoon_win_residual` say what a win of the reduction is worth: a forgery that verifies in the reduction's transcript under the base key or a key an issued tweak gives converts to one for the base key and base oracle on ⟨μ, ρ⟩, and in Z_q[x]/(x^N+1) to z' and a residual within the bound of `raccoon_residual`. `raccoon_reduction_weak` in `Weak.lean` composes these into one statement over Z_q[x]/(x^N+1): the adversary gets signatures under ρ0 and issued handles, outputs (μ, ρ, σ) and wins if ρ is ρ0 or was issued, μ was not signed under ρ and σ verifies under the key ρ gives, and the runs it wins number at most the runs in which the reduction holds ⟨μ, ρ⟩ not asked of the base signer and a σ' passing `rverify` for the base key and base oracle within B + τ·bs + τ·be + (τ·(2^(νt−1) + q mod 2^νt) + 2^(νw−1) + 2·(q mod 2^νw))·√(kN), for bs and be bounds on the whole tweak of ρ0 and of every issued handle, plus the two terms of the next section. the oracle's range is a finite type of challenges that are sums of τ signed monomials. it takes the tweak seeds uniform over a finite set and independent of the keys and coins, where the note needs only min-entropy. freshness is of the message under its handle, as in the game of `Game.lean`. the base proof's own steps, from the relation to SelfTargetMSIS and MSIS, are not here. nobody else has read any of it.

## without the three assumptions

`raccoon_reduction_weak` has tweaks g of uniform seeds in S, a bound m on the seeds whose tweak gives one key under any one parent in place of an injective key map, and no bound on the tweaks' secrets and errors:

    Pr[real game won] ≤ Pr[short vector] + Pr[the tweak of an issued handle is larger than bs or be] + 3·(Q_H + Q_ρ + 1)·m·Q_ρ/|S|

`Msis.lean`: `rverify_iff_stmsis` restates the short vector as a SelfTargetMSIS solution for [A | I | −t], `fork_msis` turns two of them with one commitment and different challenges into a nonzero (z, u, c) with A·z + u − c·t = 0 within twice the bound, and `fork_one` and `fork_family` count the forking lemma. `Fork.lean` has an algorithm that only asks the hash as a tree `HA`, with the i-th query answered by the i-th of q uniform answers. `fork_index`: with acc the runs that win at some query and the answer at that query redrawn, frk ≥ acc·(acc/q − 1/|C|), counted. `fork_pair_msis`: a forking pair asked the same query there (`HA.query_prefix`), so its two outputs share the commitment and `fork_msis` applies, for challenges that the answers map to injectively. `lazy_count` in `Lazy.lean`: an `HA` that asks no query twice and at most n queries has the same transcript distribution under a uniform function Q → C as under n uniform answers in order, counted for any property of the transcript, with `trL_out` and `trL_query` reading the output and the queries off it. `prog_real_le` in `Prog.lean` is the base proof's programming step as an instance of `until_bad`: the commitment slot of a hash point is widened with one dummy for each signature, the reduction's oracle exchanges a signature's commitment with its dummy once that signature is made, and so the challenge of each signature is the oracle at a point no earlier query reaches. for an adversary that asks the hash q times and for N signatures, with coins uniform and at most m coins to a commitment,

`St.lean` is the chain without the forking step. `hd_le_hmlwe_st`, `hd_final2_st`, `hd_kdf_st`, `rhs_draw_st`, `hd_all_st`, `hd_all_mu_st`, `hd_all_seed_st` and `hd_all_retry_st` are their namesakes with the term Q/|C| + √(Q·Pr[extractor solves msis]) and the uniform-key term dropped, so the chance the game is won is at most the ideal weight of `gameEvS` at the real key plus 2^-74 and the remaining terms, and ch need not be injective. `hintEv_st`: that event gives (z, u) within the bound with A·z + u − c·t = up w for c the oracle's answer at the key, the forgery's base message and w, which is a SelfTargetMSIS solution for [A | I | −t] at the bound itself and not twice it. writing the weight at the real key as the weight at a uniform key plus the difference gives a SelfTargetMSIS term and a Hint-MLWE term with no square root, and that split is not a statement of its own. `estimate.py` at half of tpow2's B_MSIS gives 490 blocks which is 143.1 bits where the forked bound has 440 and 128.5, taking SelfTargetMSIS at the cost of MSIS at that bound. the counting is still of a classical adversary. `notes/qrom.md` goes through the hops for an adversary that asks the hash in superposition, by hand and not in lean. `notes/selftarget.md` asks what discharging that assumption would cost. the fourier route of eprint 2026/3637 wants 2^787 for a 128-bit auxiliary instance, while pretzel's secant route costs sqrt(κ) for Λ_max = 4π²·t·r²/ln 2, linear in the auxiliary noise where the other is exponential, which tops out near 112 bits at r = 0.2869. their adaptivity caveat does not reach us, since `hintEv_st` extracts at the base key and an xpub gives relations between key columns and not a kernel vector of any one of them. neither touches the (2Q+1)² query factor, so the parameters stay where they were.

`Two.lean` is the extraction the secant route would use in place of the self-target assumption. `two_msis`: two SelfTargetMSIS solutions with one commitment that differ anywhere give a nonzero (z, u, c) with A·z + u − c·t = 0 and (z, u) within the sum of the bounds, under any two oracles and messages and whether or not the challenges differ, and `fork_msis` is the case where they do. `two_rverify` is the same for two signatures that pass `rverify`. `hintEv_two` is the same for the hint-form event of two runs at the base key, on the vectors `fzT` rewrites, and `hintEv_two_handle` asks only that two forgeries under one handle differ in (c, z). these are statements about two responses in hand, and getting two from one quantum forger is the part that is not in lean. `notes/hybrid.md` composes the measure-and-reprogram step, the rotation of 2026/3637 and pretzel's theorem 5.2 into a bound by Hint-MLWE and one auxiliary MLWE with no MSIS term, linear in the forger's success, at κ = 2^(5.19·t) and with the (2Q+1)² kept. that route never extracts, so `Two.lean` serves pretzel's own route and not that one.

    Pr[real game won] ≤ Pr[won with the signer's challenges drawn at dummy points] + q·N·m/|Coin|

in `raccoon_reduction_weak` and `prog_real_le` the adversary is one tree for every ω', and ω' holds the key, so those two are about an adversary that is not given the key. `Keyed.lean` removes that: each is stated for any finite Ω', so it holds on every fibre of ω' with the adversary chosen for that fibre, and `fibre_sum` adds the counts. `raccoon_reduction_keyed` and `prog_real_le_keyed` have the same bounds for an adversary that depends on all of ω' and not on the tweak seeds or the signer's coins. in `raccoon_reduction_keyed` ω' also holds the secret and the signer's coins, so the adversary class is larger than the game's.

not in lean: the gaussian tail behind D. the step after programming that rests on an assumption, which replaces the key by a uniform one while the signer answers from hints (Hint-MLWE), is in lean as a difference term in `hd_le_msis` below. `comp_count` in `Comp.lean` joins the programmed game to `Fork.lean`: for fixed coins the adversary and the programmed signer are one `HA` over the widened oracle, `HA.memo` answers a repeated query from a table so no point is asked twice, and by `lazy_count` the run over a uniform oracle has the law of that algorithm's output on q + N uniform answers. it counts a property of the run's end only, so a win that reads the oracle at the forgery's point needs that point asked before stopping. `Link.lean` joins the hd theorem to the programming step. `toSA` is the reduction written as an adversary against the base signer: it issues the tweaks, redirects hash queries, asks for a signature on ⟨μ, ρ⟩ and converts it. `toSA_run` shows its run in the base game is the run the hd theorem counts short vectors in, and `link_count` is that as a count over a uniform oracle on the widened points, so the short-vector term of `raccoon_reduction_keyed` is the left side of `prog_real_le_keyed` for `toSA`. `toSA_fits` and `toSA_asks` carry the query bounds across, for an adversary that asks for at most a fixed number of signatures (`Adv.signs`). `short_le_prog` in `Chain.lean` is `link_count` and `prog_real_le_keyed` as one inequality. the signer's coins are γ of uniform seeds in a finite type, so they may have any distribution a finite seed space gives, m bounds the seeds that give one commitment, and the adversary depends on the key and not on the signer's seeds. for any property P of the oracle, the randomness and the run's end,

    Pr[P on the reduction's run in the hd theorem] ≤ Pr[P in the programmed game] + q·N'·m/|Coin|

`hd_le_prog` in `Final.lean` is that with P the short-vector event multiplied into `raccoon_reduction_keyed`. the randomness is ω0 which holds the key, ns signer seeds, n tweak seeds and the oracle, and the adversary is given ω0, asks the hash q_h times, for at most n tweaks and for at most ns signatures:

    Pr[hd game won] ≤ Pr[short vector for the base key in the programmed base game]
        + q_h·ns·mc/|Coin| + Pr[an issued tweak has ‖s'‖ > bs or ‖e'‖ > be]
        + 3·(q_h + n + 1)·m·n/|S|

mc bounds the signer seeds that give one commitment and m the tweak seeds that give one key. the first term on the right is a game in which the signer's challenges are oracle values at points no hash query reaches, and nothing after it is in this statement. `fork_count` in `Forked.lean` is the other end as one inequality. for a hash-only algorithm that asks no point twice a run wins at one query at most (`HA.query_inj`), so the q places add up. the extractor runs the algorithm, finds the query it won at, redraws that answer, runs again and subtracts the two outputs (`forkSol`). with acc the fraction of winning runs over the key part and q uniform answers, and ext the fraction of (run, redrawn answer) for which the extractor's output is a solution of norm 2B for [A | I | −t],

    acc² ≤ q·(ext + acc/|C|)

which is ext ≥ acc·(acc/q − 1/|C|). an earlier version counted the keys for which a solution exists in place of ext, which bounds nothing since short solutions exist for every key.

`asked_count` in `Asked.lean` is the step from a property of the run's end to a win at a query. `HA.final pt` asks the oracle at the point of the output before stopping and returns the output with the answer, and after `HA.memo` no point is asked twice. for an algorithm of at most n queries and any property V of the output and the oracle's value at its point, the fraction of uniform oracles under which V holds is at most the fraction of n + 1 uniform answers under which V holds of the output and the answer at a place where the point was asked, which is the shape of `winsAt`.

the short-vector event in `raccoon_reduction_weak`, `raccoon_reduction_keyed` and `hd_le_prog` is `shortEv`, which names the vector: for a forgery (μ, ρ, σ) it is (c, z − c·s'_ρ, the commitment of σ under vk_ρ) on the message ⟨μ, ρ⟩, where the statements had an existential. `winsAt`, `fork_pair_msis` and `fork_count` take a map e that places (key, message, commitment) among the algorithm's hash points and may depend on the randomness, so the widened points of the programmed game fit.

`acc_bridge` in `Bridge.lean` is `asked_count` in the terms of `fork_count`. algorithms a ω end in o, `sol ω o` is a candidate (message, commitment, z, u) and `cR ω o` the challenge it was made for, with A z + u − cR·t = up w. the fraction of uniform oracles under which cR is the oracle's challenge at the candidate's point and (z, u) is within B is at most the fraction of n + 1 uniform answers that `winsAt` some query, for the algorithm that asks the candidate's point before stopping, asks no point twice and outputs the candidate. with `fork_count` that is ext ≥ acc·(acc/(n+1) − 1/|C|) for acc the first fraction. with the real key t = A s + e the extractor's task is no problem at all, since (c·s, c·e, c) is a solution, so the chain means something only after the key is replaced by a uniform one, which is the MLWE hop.

`Inst.lean` instantiates it for the programmed game with any key, signer and adversary. `eW` is where (key, message, commitment) is hashed there, the commitment sent through the exchange, and `bW` is the adversary with the programmed signer that asks the candidate's point before it stops, asks no point twice (`bW_noRep`) and outputs the candidate. `short_acc`: the runs of the programmed game that end in `shortEv` are, as a fraction, at most the runs of `bW` over q + N + 1 uniform answers that win at a query. `fork_count` then applies to `bW` with `eW_inj`.

so the lean statements now line up from the hd game to the extractor's output: `hd_le_prog`, then `short_acc` on its first term, then `fork_count`. as a chain they are for the real key and the real signer, where the extractor's task is trivial. the step that makes it non-trivial replaces the key by a uniform one while the signer keeps answering, under Hint-MLWE. `fork_count` holds for any algorithm and key. `short_acc` holds for any key and any signer whose commitment is a function of its coins alone, which the signer after the step is not. `hint_acc` and `runH_fork` below are the counterparts that hold after it.

`Hint.lean` has two pieces toward that step. `baseSg_hint`: with t = A s + e, a signature on coins (r, e₂) and challenge c is a function of the key and the hint (c, c·s + r, c·e + e₂), with commitment round(A z − c·t + y), so the programmed signer needs the secret only through the sample Hint-MLWE gives. `fork_count_prob` is `fork_count` as fractions, solved for acc:

    Pr[a run wins] ≤ q/|C| + √(q·Pr[the extractor's output is an msis solution])

after the step the commitment round(A z − c·u + y) depends on the challenge, and `progSys` takes the commitment as a function of the coins alone. `Hop.lean` has the game in a form that allows it. `runH`: signature n takes its challenge c at a dummy point and then enters its commitment Wh coin c in the table hash queries are sent through. `runH_eq`: for a commitment that does not depend on the challenge, and no two of the N coins on one commitment, it is `runSim` of `progSys`. `comm_col_count` bounds the other coins by N²·mc/|Coin| and `prog_le_runH` is the count. `hintGame` is `runH` with key u and a hint oracle that signature n asks once at its coin and its challenge, `hintRun` is `hintGame` with the oracle (c·s + r, c·e + e₂), and `hintRun_real` shows that at u = A s + e it is `runH` with the base signer.

`runH` returns the end of the run and its table of commitments, and in it a forgery's hash point is taken from that table (`ptH`). `prog_le_runT` in `Tab.lean` moves the forgery's point of the programmed game there: the two points differ only if the forgery's commitment is one a coin of an unissued signature would give, which is a bad run of the adversary that asks its forgery's point before it stops (`SA.fin`, `fin_nbad`), and costs (q_h+1)·ns·mc/|Coin|.

`hintEv` in `Top.lean` is the event of the hint-form game: the forgery is fresh, its challenge is the oracle's at `ptH`, and the vector is short. `hd_le_hint` multiplies `hd_le_prog`, `prog_le_runT` and `hintRun_real`, for a key t = A sk + e0:

    Pr[hd game won] ≤ Pr[hintEv in hintRun at the real key]
        + (ns + q_h + 1)·ns·mc/|Coin| + q_h·ns·mc/|Coin| + Pr[an issued tweak is large]
        + 3·(q_h + n + 1)·m·n/|S|

the two worlds of Hint-MLWE are `hintRun` at t and `hintGame` at a uniform u, and `hintEv` is a function of the key, the oracle and the run in both. `comp_countH` in `CompH.lean` is `comp_count` for `runH` with any key, commitment and signer.

the forking count for that game is in `ForkG.lean`, `Ann.lean` and `Uni.lean`. the forgery's hash point depends on the table at the end of the run, so it is not a function of the forgery alone and `winsAt` does not fit. `winsG` and `fork_countG` take the point and the candidate from the run's output and need only that the point determines the commitment. `bH` is the game as a hash-only algorithm that asks the forgery's point before it stops and asks no point twice, with each query carrying a commitment: its own for a hash query and for the last one, and a dummy for a signer's. `bH_erase`: without the commitments it is `toHAh` with `HA.final` and `HA.memo`. `bH_ann`: in a run whose forgery is on a key no signature was made for, the query at the forgery's point carries the forgery's commitment. two forked runs share the query at the fork, so they share the commitment. `toSA_base` gives that freshness from the forgery's: every message the base signer saw is an encoding of a message the adversary asked. `hint_acc` and `runH_fork`, for any key u, derived keys, commitment and signer, with Q = q_h + ns + 1:

    Pr[hintEv] ≤ Pr[a run of bH wins at a query] ≤ Q/|C| + √(Q·Pr[the extractor's output is an msis solution for [A | I | −u]])

where the first is a count over the oracle against a count over Q uniform answers.

`Whole.lean` puts these together as probabilities. `gameEv key` is `hintEv` in the hint-form game with public key `key`: the derived keys are key + A s'_ρ + e'_ρ (`pkU`), the adversary is a function of `key` alone, and signatures come from the hint oracle on (sk, e0). `hd_le_hint_prob` is `hd_le_hint` divided out, ending in Pr[gameEv t]. `game_fork` is `hint_acc` and `runH_fork` for a uniform key, ending in `forkExt`, which says the run wins at a query and, with that answer redrawn, the difference of the two outputs is an MSIS solution of norm 2·Br for [A | I | −key]. `hd_le_msis`, for t = A sk + e0, an injective challenge map and Q = q_h + ns + 1:

    Pr[hd game won] ≤ Q/|C| + √(Q·Pr[forkExt])
        + (Pr[gameEv at t] − Pr[gameEv at a uniform key])
        + (ns + q_h + 1)·ns·mc/|Coin| + q_h·ns·mc/|Coin|
        + Pr[an issued tweak is large] + 3·(q_h + n + 1)·m·n/|S|

the difference in the second line is the Hint-MLWE term. it is stated as the difference of one event between two instances of one game, not bounded: it is the advantage of the distinguisher that is given A, a key and the hint oracle, runs the reduction and the adversary and outputs `gameEv`. for that distinguisher to exist s' and e' must not depend on the secret part of ω0, which the theorem does not require. Pr[forkExt] is the success of an MSIS solver for a uniform key and is not bounded either.

`Pre.lean` and `Hmlwe.lean` put that term in the form Hint-MLWE has, where the challenger and not the adversary picks the challenges. `runS` is the programmed game driven by a list of samples: signature i uses sample i and the oracle is programmed to its challenge at the dummy point. `runS_count`: with the challenges uniform, a property of the oracle seen and the run's end has the same probability as in `runH`. `hintS u smp` is the hint-form game with key u on samples (c_i, z_i, y_i) and reads no secret, `hsmp` is the list (c_i, c_i·sk + r_i, c_i·e0 + e₂_i), and `gameEv_pre` gives Pr[gameEvS key] = Pr[gameEv key] for `gameEvS`, the event computed from `hintS` on `hsmp`. `hd_le_hmlwe` is `hd_le_msis` with the second line replaced by

    Pr[gameEvS at t] − Pr[gameEvS at a uniform key]

so the term is the difference of one function of (key, samples, tweaks, adversary's randomness) between key = A·sk + e0 and a uniform key, with the same samples on (sk, e0) in both.

`Asm.lean` has `hd_final`, the bound for tweaks (sP, eP) that are functions of ρ alone, with three terms changed. `gameEvS_dist`: `gameEvS` is then `distD key samples H ρs`, a predicate with no argument that depends on sk or e0, so the second line is the Hint-MLWE advantage of `distD`. `extU` is the forking extractor as a function of the uniform key and the randomness, `forkExt_sol` shows its output satisfies `msisSol` (A z + y − c·u = 0, c ≠ 0, norm at most twice the bound) whenever `forkExt` holds, and Pr[forkExt] is replaced by Pr[extU solves MSIS at a uniform key]. a handle's tweak is its parent's plus a fresh one and only the account and handles below level D have children, so with bs and be the bounds on a fresh tweak the norm bound has τ·D·bs + τ·D·be, and `tail_union` replaces Pr[an issued tweak is large] by n·Pr over one seed [‖sP‖ > bs or ‖eP‖ > be].

`tail.py` bounds that one-seed probability for the rounded gaussian the signer samples, by a chernoff bound with the sub-gaussian proxy σ² + 1/4 computed from the exact probabilities:

    sigma_t 48: proxy 2304.2500 (sigma^2 2304), Pr[|s'| > bs] <= 2^-109.8, Pr[|e'| > be] <= 2^-137.3
    sigma_t 64: proxy 4096.2500 (sigma^2 4096), Pr[|s'| > bs] <= 2^-109.8, Pr[|e'| > be] <= 2^-137.3

table 2's factor e^(1/4) on σ√(Nℓ) therefore gives 2^-110 a tweak for s' and not 2^-128. `estimate.py` and `params.py` now take the factor from `tail_factor`, which solves the same bound for 2^-148, which is 2^-128 after 2^20 tweaks: 1.332 on σ√(Nℓ) and 1.295 on σ√(Nk) in place of 1.284. it enters the MSIS bound of the proof only, so the verifier's constants and the vectors are unchanged. B_MSIS/q goes from 0.5880 to 0.5882 on the margin set and from 0.6046 to 0.6049 on pow2 with SIS blocks 441 and 439 as before, and the first set's block goes from 441 to 440.

`Tail.lean` has the step from a coordinate's proxy to the norm. `norm_sq_tail`: for d independent coordinates that are sub-gaussian with proxy V and c > 1,

    Pr[c²·V·d ≤ Σ Xᵢ²] ≤ (c²·e^(1−c²))^(d/2)

by writing exp(θx²) as the moment generating function of a standard gaussian at √(2θ)·x, which gives E exp(θX²) ≤ (1 − 2θV)^(-1/2), and a chernoff bound at θ = (1 − 1/c²)/(2V). `rounded_subgaussian`: a variable of proxy v plus an error of mean zero within 1/2 has proxy (√v + 1/2)², from hoeffding's lemma. `integral_round_sub` gives that mean for a law that is symmetric about 0 with no mass on the ties, and `rounded_gaussian_tail` puts the three together for the sampler's ideal output: for d independent gaussians of variance v rounded to the nearest integer, Pr[c²·(√v + 1/2)²·d ≤ Σ round(Yᵢ)²] ≤ (c²·e^(1−c²))^(d/2), with no hypothesis left but independence and the law. `tweak_tail` is the same for a sum of n tweaks, with n·(√v + 1/2)² in place of (√v + 1/2)², for rows that are independent of each other and n independent gaussians within a row, which is the bound `tail_factor` solves. all depend on lean's three standard axioms only. `tail.py`'s proxy σ² + 1/4 comes from a grid and is not proved, so `tail_factor` now uses (σ + 1/2)², which makes the factors 1.342 and 1.305 at σt 64. no set's own block count moves and B_MSIS/q rises by 0.0001 or 0.0002. the upstream estimator's SIS block on the new bounds (`upstream/run-sis.py`, `upstream/out-sis.txt`) is 440 on the first, tight, margin and tpow2 sets and 438 on pow2, where it was 439.

what is not done: sk, e0 and the r_i, e₂_i are functions of a uniform sample, which is what a sampler run on random bits is, and their distance from the gaussians of Hint-MLWE is not part of the theorem.

`Ext.lean`: `extU` as defined tries every query index, which is Q + 1 runs of the adversary. `ext2` takes the index from the first run, as the place where that run asked the hash point of its own output, and runs once more with that query answered by the new challenge. `ext2_sol` shows its output is an MSIS solution on the forking event for an algorithm that asks no point at two places, which `bH_uniq` gives for the reduction, and `hd_final2` is `hd_final` with `extU2`. so the solver in the bound is two runs of the reduction and one difference.

`Cost.lean` counts that in runs and hash queries. `ext2R` is the extractor written against a function `run` from a tuple of hash answers to a run's transcript and output, `extU2_runs` says `extU2` is `ext2R` over runs of the reduction, and `ext2R_two` says `ext2R` reads `run` at the tuple it is given and at that tuple with the fork index's answer replaced, and nowhere else. `uniB_run_le`: a run of the reduction has at most qh + ns + 1 hash queries. `Adv.deep_of`: a path of the adversary's tree has at most qh + n + ns nodes. so the solver is two runs, each one path of the adversary's tree with at most qh + ns + 1 hash answers. the work of the reduction at a node, which is a table lookup or one base signature converted, and the search of the first transcript for the fork index are not counted, and there is no machine model: the adversary is a tree.

`Ckd.lean` and `ckd.md`: public child derivation as in bip32, a tweak a step, with the tweak and the child's chain code a hash of the parent's chain code, its key identifier and the index, and at most 31 tweaks from a seed node. `runK` is the game with that hash sampled lazily by path, `runK_flat` proves it is the game of `Game.lean` for an adversary that keeps the table of paths, and `hd_ckd` is the bound of `hd_final2` for it with no term for a large tweak, since derivation takes the first counter whose tweak is within the bounds. `sign hd` and `sign pub` are the two sides in `sign.cpp`, and `ckd.py` repeats them with `toy.py`'s arithmetic: for 300 paths of which 30 are at depth 31, 300 of 300 keys and extended public keys from the account's extended public key alone match the private side's, and 300 of 300 signatures verify in `verify.cpp` and `toy.py`.

`Kdf.lean`: the same game with the derivation hash keyed by a node's chain code and key identifier and asked by the adversary itself. `hd_kdf` is the bound of `hd_ckd` for it, and `walk_count` bounds the runs in which a key the wallet derives is not a handle the game issued by (2n+1)·m·n/|S|. `KdfWalk.lean` puts the two in one inequality: `walk_runs` is `walk_count` counted over the hash, the account and the coins as well as the seeds, and `hd_kdf_walk` bounds the chance that the adversary forges or the run does not end with the invariant by the bound of `hd_kdf` plus (2n+1)·mk·n/|S|.

`Hard.lean`: hardened derivation in the random oracle model. `hard_seed` says a game given the hash at points that hold a seed node's uniform secret is won at most q/|K| more often than the game given independent uniform values there, for q hash queries, so a hardened child is an independent seed node. `KdfHard.lean` joins this to `hd_kdf`: `hd_kdf_hard` is the game of `hd_kdf` with the account's material taken from the hardened hash at the points of a uniform secret κ and with an adversary that also asks that hash qH times, and its bound is that of `hd_kdf` against the same adversary with one fixed table answering those queries, plus qH/|K|.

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

## fewer signatures

the 49-bit modulus and the 9 by 9 matrix come from table 2 at Q = 2^60 signatures per base key. `estimate.py Q n bits` fixes σt, σw and τ by table 2 at a cap of 2^Q, and searches N, k, ℓ, q, νt and νw for the smallest spend with MLWE of the key, MLWE with hints and MSIS at the bound of `raccoon_residual` all at least `bits` of core-SVP. the spend is the rounded key with a seed and a hash of the full key, and the signature with z and h entropy-coded.

    $ python3 estimate.py 20 1000 128
    ml-dsa-44 mlwe block 424
    reference: N 256 k 9 l 9 q 2^49.0 tau 23 nu_t 35 nu_w 38 Q 2^60 n 1000
      mlwe key 679 (198 bits), mlwe with hints 645 (188 bits), msis 462 (135 bits)
      on chain: key 4081 + signature 13456 = 17537 bytes
    cap 2^20 signatures, depth 1000, at least 128 bits on all three:
      candidate: N 256 k 5 l 4 q 2^30.0 tau 23 nu_t 16 nu_w 19 Q 2^20 n 1000
      sigma_t 2^5.6 sigma_w 2^20.5 sigma 2^4.6  B2,z 2^27.4  B_MSIS/q 0.413
      mlwe key 490 (143 bits), mlwe with hints 439 (128 bits), msis 441 (129 bits)
      on chain: key 2289 + signature 3550 = 5839 bytes

    cap    k l  q      key   signature  spend
    2^16   5 4  2^30   2289  3145       5434
    2^20   5 4  2^30   2289  3550       5839
    2^30   6 5  2^33   2545  4574       7119
    2^40   7 6  2^39   2961  6210       9171

`toy.py` is keygen, RandPK, sign and verify at that candidate with the prime q = 2015·2^19 + 1 = 1056440321, which is 1 mod 512 and 1 mod 2^νt and 2^νw:

    $ python3 toy.py 2000 20
    q = 1056440321 = 2015 * 2^19 + 1, prime, q mod 512 = 1
    mlwe key 491 (143 bits), mlwe with hints 440 (128 bits), msis 441 (129 bits), B_MSIS/q 0.420
    2000/2000 signatures verify at depths 0..20, largest norm / B2,z 0.398
    residual bound held on 2000/2000, largest lhs/rhs 0.662
    z: deviation 2^20.45, 22.50 bits each. h: range -14..14, 3.52 bits each
    on chain: key 2288 + signature 3548 = 5836 bytes (estimate.py: 2285 + 3550)

bytes. the key is a 16-byte seed for A, a 32-byte SHAKE256 of the full key and the rounded key at 14 bits a coefficient, 2288 bytes. the signature is the 32-byte challenge hash, then each coefficient of z and of h as a sign bit, k low bits (20 for z, 1 for h) and the rest in unary, zero padded to 3600 bytes. a zero has no negative form and the padding must be zero, so a signature has one encoding. over 200 signatures the unpadded length is 3547 bytes at the mean with deviation 5, so 3600 is ten deviations out. a spend is 5888 bytes.

    $ python3 toy.py emit 6 params.h vectors.txt
    $ g++ -O2 -o verify verify.cpp && ./verify vectors.txt
    54 vectors, 6 valid, 0 mismatches

`verify.cpp` is a second implementation of the verifier, from bytes, with its own SHAKE256 and transform. each valid vector comes with eight that must fail: a bit flipped in the challenge hash, in z or h, in the padding, in the digest, in the seed and in the identifier, and the signature one byte short and one byte long. a flipped low bit of the rounded key is not among them, since it often leaves the rebuilt commitment unchanged and the verifier then accepts (92 of 1800 such keys over the 6 valid vectors): the signature binds the full key through the identifier and the rounded key only through what the output commits to.

a fourth argument to `estimate.py` sets the verifier's bound to that multiple of the root mean square norm of an honest signature at full depth, in place of table 2's worst case. `python3 estimate.py 20 1000 128 1.15` gives N 256, k 5, ℓ 4, q about 2^29, νt 17, νw 20 at key 1969 + signature 3402 = 5371 bytes, with 152, 136 and 129 bits. with the prime 531628033, 300/300 signatures verified at depths 0 and 1000 and the largest norm was 0.904 of the bound. `RG_SET=tight` selects it in `toy.py`. encoded with no low bits for h and padded to 3480 bytes, the key is 1968 bytes and a spend is 5448. over 3000 signatures at depth 1000 all verified, the norm was 0.869 of the bound at the mean with deviation 0.013 and 0.911 at most, which puts the bound 10.2 deviations up, and the unpadded length was 3427 at the mean with deviation 5.3 and 3444 at most, which puts 3480 ten deviations up. the deviations are measured and no tail bound is proved.

    $ RG_SET=tight python3 toy.py emit 6 tight/params.h tight/vectors.txt
    $ g++ -O2 -DRG_PARAMS='"tight/params.h"' -o verify verify.cpp && ./verify tight/vectors.txt
    54 vectors, 6 valid, 0 mismatches

timing. on an idle Apple M2 with clang -O2, a verification takes 150 us (five runs of 1800, 149.9 to 153.0 with one at 178.1) against 28.1 us for an ECDSA verification in libsecp256k1 built from the node's tree with the node's table sizes, which is 5.4 times. on a busy x86 laptop the same pair gave 6 to 12 times. about half the time is expanding A with a plain SHAKE256. the tight set takes 142 us there, 5.1 times. `bench.cpp` times the node's own verifiers the same way on the same machine (portable SHA-256 and SHAKE, no hardware hashing):

    ecdsa verify 28.18 us (best of 15 passes over 2000)
    Falcon-512           n=40 mean     12.9 us min     12.4 max     13.5 | x ECDSA mean   0.46 max   0.48
    ML-DSA-44            n=40 mean     46.0 us min     45.0 max     47.7 | x ECDSA mean   1.63 max   1.69
    ML-DSA-87            n=40 mean    121.5 us min    117.4 max    125.2 | x ECDSA mean   4.31 max   4.44
    SLH-DSA-SHA2-128s    n=40 mean    418.2 us min    381.4 max    465.3 | x ECDSA mean  14.84 max  16.51
    SHRINCS stateless    n=40 mean    296.7 us min    265.2 max    337.6 | x ECDSA mean  10.53 max  11.98

on the x86 laptop the weights were set on, with tests of another build running beside it, three runs gave ecdsa 46 to 59 us, ML-DSA-44 2.1 to 2.7 times, ML-DSA-87 5.7 to 7.3, SLH-DSA 12.8 to 17.0, SHRINCS 9.6 to 13.0 and raccoon-g 284 to 313 us, which is 4.8 to 6.8 times. DIP-12's weights for those four are 3, 8, 20 and 16. raccoon-g costs what ML-DSA-87 costs on x86 and a little more on arm64, so the same rule gives it 8. the x86 runs were not on an idle machine.

pinned to one core of the same laptop (i5-10300H, a browser running), five runs gave ecdsa 45.1 to 49.7 us, ML-DSA-87 6.2 to 7.0 times, raccoon-g 311 to 349 us which is 6.4 to 7.4 times, and the tight set 301 to 336 us which is 6.3 to 7.1 times. `toy.py emit` writes the weight as `RG_WEIGHT 8`.

tpow2 at weight 39 and νt 16, measured again. on the M2 with clang -O2, five runs of 1800 gave 142.2 to 142.7 us with one at 159.2, against 26.7 to 26.8 us for ecdsa, which is 5.3 times. on the laptop pinned to one core, the node's `raccoong.cpp` timed in `bench.cpp`'s loop beside its other verifiers gave over five runs ecdsa 50.0 to 56.8 us, ML-DSA-87 6.4 to 7.6 times and raccoon-g 336 to 393 us which is 6.2 to 7.4 times, so the weight stays 8. the loop with raccoon-g in it is not in this tree.

## signer

`sign.cpp` makes keys from a seed, adds a tweak and signs, in integers, with randomness from SHAKE256. σt 48 is a 630-entry table scanned in full with 128-bit comparisons. σw 1438693.4 is the chain z ← 13z + y run four times over a 659-entry table at σ0 50.2234, whose variance is σw² to 40 digits, with smoothing ε 2^-211 a step. reductions are branch-free and the binary has no div instruction.

    $ python3 cdt.py > cdt.h
    $ g++ -O2 -o sign sign.cpp && g++ -O2 -o verify verify.cpp
    $ ./sign vec 240 3 1 v.txt f.txt && ./verify v.txt && python3 test_sign.py v.txt f.txt

240 signatures a set at depths 0 to 3 and 8 a set at depths 0 and 1000 verify in `verify.cpp` and `toy.py` and re-encode to the same bytes. over 512000 samples the deviations are 1.0003 and 0.9993 of their targets. under valgrind with the seed, the tweak and the signing randomness marked undefined (`./sign ct`), memcheck reports no branch or index that depends on them, on both sets with gcc 13 at -O2, and reports 2 when the accept bit is left marked. signing takes about 20 ms on the laptop and 6.7 ms on the M2. `./sign dudect 4000` times signing under one fixed key against a fresh key each time in random order, drops the slowest tenth and prints Welch's t: on the idle M2 with clang, three runs a set gave t of -2.56, 1.60 and 1.45 on the first set and -2.96, 3.50 and 1.85 on the tight set, with means within 0.2 percent, under the 4.5 that test takes as a leak. sign wipes its randomness and its copy of the secret on return. clang 18 at -O2 and -O3 on the first, tight and margin sets and gcc at -O3 report nothing under the same valgrind run. division and remainder in the source are by constants or in the public table setup. `wipe_key` zeroes a key's secret, and keygen and tweak wipe their gaussians and their stream. `./sign dudect 4000 rnd` holds the key and times fixed signing randomness against fresh: on the M2 with a node and a VM running (load 4), three runs a set gave t of 0.40, -0.30 and 1.65 on the first set and -1.55, 0.02 and -0.07 on the tight set. with these changes valgrind still reports nothing on the first, tight and margin sets (gcc -O2) and 40/40 signatures verify in both verifiers. not done: the commitment and challenge of a rejected attempt are treated as public, and `tweak` takes ρ as a seed for s' and e' which is this repo's derivation and not the paper's.

## ctgauss

the scheme samples rounded gaussians, `toy.py` rounds python's float gaussian, and `sign.cpp` above replaces that with a discrete gaussian from tables which is a different distribution. `ctgauss` computes the rounded gaussian itself in constant time for σ² a power of two, so `RG_SET=pow2` is the margin set with σt² = 2^12 and σw² = 2^41 in place of table 2's minima 48 and 1438693, and `params.h` then carries `RG_LGS2T` and `RG_LGS2W`, which make `sign.cpp` draw every gaussian from `ctgauss_pair` on 32 bytes of the SHAKE256 stream an attempt.

    $ RG_SET=pow2 python3 toy.py emit 6 pow2/params.h pow2/vectors.txt
    $ cc -O2 -c ctgauss/ctgauss.c
    $ g++ -O2 -DRG_PARAMS='"pow2/params.h"' -o sign sign.cpp ctgauss.o
    $ g++ -O2 -DRG_PARAMS='"pow2/params.h"' -o verify verify.cpp && ./verify pow2/vectors.txt
    54 vectors, 6 valid, 0 mismatches

`estimate.py` gives key 549 blocks (160 bits), hints 477 (139) and msis 439 (128). the signature is 3698 bytes at the mean with deviation 4.8, padded to 3768, so a spend is 6056 bytes. `RG_SET=pow2 python3 -I tailbound.py` proves the padding fails with chance at most 2^-82.8 and the norm check at most 2^-2491, and its model is the rounded gaussian that ctgauss computes. 40/40 signatures at depths 0 to 3 and 8/8 at depths up to 7000 verify in `verify.cpp` and `toy.py`. over 512000 samples the deviations are 1.0004 and 0.9988 of their targets. valgrind `ct` reports nothing (gcc -O2), with the accept bit of an attempt declared public. signing takes 38 ms with gcc and 28 ms with clang on the laptop and 21 ms on the M2 under load, against 20 and 6.7 for the table sampler.

`./sign dudect 2000 rnd` gives |t| up to 24 on this build: one fixed seed has one fixed number of rejected attempts, and over six fixed seeds the mean ran from 19927 to 20938 us around 20400 for fresh seeds, in both directions. the number of attempts is public in ctgauss and independent of the accepted samples. `dudect 2000` over the key gave t 1.23.

the upstream estimator at 6876cd0 was run on this set (`upstream/sets-pow2.json`, output in `upstream/out-pow2.txt`): usvp blocks 548 for the key and 477 for the hints against 549 and 477 here, SIS block 439 against 439, and bdd, its best attack on MLWE, at 538 and 467, which at 0.292 a block is 136 bits for the hints. SIS at 439 is 128 bits.

`polar_dist.py` measures the distance of the polar formula on a grid from a rounded gaussian by enumerating every input pair of b bits and comparing the exact distribution of the output pair with two independent rounded gaussians:

    lg_sigma2 4 b 12: sd 2^-12.79  renyi2-1 2^-14.71
    lg_sigma2 4 b 13: sd 2^-14.19  renyi2-1 2^-16.50
    lg_sigma2 4 b 14: sd 2^-15.79  renyi2-1 2^-18.27
    lg_sigma2 4 b 15: sd 2^-17.48  renyi2-1 2^-20.34
    lg_sigma2 8 b 12: sd 2^-10.06  renyi2-1 2^-10.13
    lg_sigma2 8 b 13: sd 2^-11.52  renyi2-1 2^-12.08
    lg_sigma2 8 b 14: sd 2^-13.04  renyi2-1 2^-13.97
    lg_sigma2 8 b 15: sd 2^-14.59  renyi2-1 2^-15.99

a bit of b takes about 1.5 bits off the statistical distance and 2 off the renyi divergence of order 2, and a bit of lg σ² adds about 0.7 and 1.1. continued on those slopes to b = 64 the distance of one pair is about 2^-64 at σ² = 2^41 and 2^-85 at σ² = 2^12, and the divergence minus 1 about 2^-79 and 2^-108, so 2^20 signatures of 1152 pairs each stay within 1 + 2^-49 in divergence. at one bit of distance a bit of b, which is what counting grid points along the boundaries of the cells gives, the distance at σ² = 2^41 is 2^-40.

`binsec/` runs binsec/rel 0.11.3 with bitwuzla on the signer's own arithmetic. `sign.cpp` has it in three functions with no sampling and no public branch inside: `add_core` (t += A s2 + e2, s += s2, which is keygen and the tweak), `commit_core` (w = round(A r + e')) and `respond_core` (z, h, the norm and the accept bit). the harness marks s2, e2, r, e' and s secret with A, t, the challenge and w concrete, and `run.sh` checks each function under g++ 13 and clang++ 18 at -O1, -O2, -O3 and -Os on the pow2 set:

    24 status=secure
    control-leak status=insecure cf=[93451 / 93452 control flow checks pass] mem=[196601 / 196601 memory access checks pass]

the last line is the same harness with one branch on a secret added. `binsec/matrix.txt` has every line. the split does not change the signer's output: 12 signatures from a fixed seed are byte-identical before and after on both the table and the ctgauss builds, and `./sign ct` under valgrind is still clean. not covered by binsec: SHAKE, the loop that draws attempts until ctgauss accepts, the retry on a rejected signature, and the encoding of z and h, which are public once an attempt passes. ctgauss has its own binsec run in its repository.

`sampler-distance.md` bounds the same divergence by counting grid points against areas. for 64-bit inputs it gives at most 2^32·σ²·h² a pair, which is 2^-53 at σ² = 2^41 and only 2^-12.4 in statistical distance over 2^20 signatures, so `ctgauss/` here takes 128-bit inputs: x = a·2^-127 from 32 bytes an attempt. the bound is then 2^35·σ²·h², which is 2^-178 a pair, and over 2^20 signatures everything the signer samples is within 2^-74.9 in statistical distance of the ideal. `sampler_consts.py` computes its constants, which total 2^33.05. part of it is checked in lean, see below.

`Chi.lean` checks the step from one pair to the signer and not the count itself. `chi_event`: for a law P that sums to 1 on a finite set and an ideal law Q that is positive there and sums to at most 1, P(E) ≤ Q(E) + √(Σ P²/Q − 1)/2 for every event E. `r2_pow`: Σ P²/Q of k independent samples is the k-th power. `pow_sub_one_le`: (1 + x)^k − 1 ≤ 2kx when 2kx ≤ 1. `signer_distance` puts in 1152·2^20 pairs at 2^-178 each and gives 2^-74 on every event, against the 2^-74.9 above since it bounds (1 + x)^k − 1 by 2kx and not kx. `cell_alg` is the inequality of `sampler-distance.md` that turns a count and an area into one term of the sum, and `push_event` writes the chance that a function of a uniform sample lands in E as a sum of its law.

`Grid.lean` and `Polar.lean` hold the first pieces of the bound for one pair. `few_squares`: a set whose coordinates each vary by at most h meets at most 4 grid squares. `count_area`: the number of grid points in a measurable set times h² is within h² times the number of squares that hold a point of the set and a point outside. `mixed_frontier`: such a square holds a point of the frontier. `psi_ymap`: ψ undoes the polar map on the punctured disc. `psi_lip`: the lipschitz bound on ψ between two radii. `Area.lean` has `frontier_pre`, that a frontier point of a preimage under the polar map is 0 or the image under ψ of a frontier point, and `area_pre`, the area of a preimage as the integral of exp(−|y|²/(2σ'²))/(2σ'²) by change of variables. `Cell.lean` has `rect_count`, the count for the preimage of one closed rectangle within h²·(16n + 1) of its area when each side is cut into n pieces that ψ moves by at most h, and `frame_area` for the area between two nested preimages. `Samp.lean` states the cells, the grid and the sampler's count, and `cell_dev` is the count for one cell: with the sampler rounding correctly outside δ of the half-integers, n_c·h² is within h²·(16n + 1) + 8δ·exp(−a²/(2σ'²))/(2σ'²) of the area of the cell's preimage. `Disc.lean` has `disc_area`, that the open unit disc has area π, `disc_count`, that its grid points times h² are within h²·(16n + 1) of π when 2/n ≤ h, and `zero_count`, the count for the cell 0 whose frontier is the unit circle and the image of a square's sides. `Lat.lean` has `lat_sum`, the sum of 1/|m|² over the nonzero integer points of a box, and `Rest.lean` has `rest_small`, the ideal mass outside a finite set of cells. `Gap.lean`, `Radii.lean` and `Term.lean` have the pieces of one term of the sum: the count and area of one cell in closed form, the least and greatest radius on a cell, and the term from a bound on the count. `Term2.lean` puts the term of one cell in closed form in its radii, for a cell that a grid point is sent to and for one that none is. `Sums.lean` sums the lipschitz part of that term over a box of cells and `Zero.lean` has the count for the cell 0 with its rounding band. `Cellt.lean` has the term of one cell from the grid and `HitSum.lean` sums its (17h²)²/A part over the cells that a grid point is sent to. `Sumt.lean` sums the whole term over the cells other than 0 of a box and `Pair.lean` has the term of the cell 0 and the step from the terms to Σ P²/Q. `Num.lean` has the numeric bounds and `Outs.lean` the facts about the sampler's own counts. `Join.lean` has `pair_join`, which bounds Σ P²/Q for the sampler's own counts by 1 plus a closed expression in h, σ'², δ, M and the harmonic sums.

`Big.lean` puts the closed expression of `pair_join` under 2^35·σ'²·h² and `PairBound.lean` has the result: `pair_bound` is Σ P²/Q ≤ 1 + 2^35·σ'²·h² for the sampler's own counts at h = 2^-127 and 4095 ≤ σ'² ≤ 2^96, and `signer_grid` is `signer_distance` with that hypothesis discharged for σ'² ≤ 2^41. `Draw.lean` goes from sums of products of a law to counts: for independent uniform draws the chance that the outputs lie in an event is the sum of Π P over the event (`prod_law`), and it is within 2^-74 of the sum of Π Q on both sides (`draw_event`). `GridDraw.lean` has that for the sampler, with a draw a grid point of the punctured disc (`grid_event`). `draw_mix` is `draw_event` for an event that also depends on other uniform randomness. `MapCoin.lean` shows that with masks γ' ∘ π the extractor and the Hint-MLWE event of the hd theorem see the coins only through π (`extU2_map`, `gameEvS_map`).

what is not in lean: `pair_bound` takes the sampler as a function from grid points to cells with two properties, a grid point whose image lies in the narrowed cell of c is sent to c and every image lies in the widened cell of its output. `ctgauss_props` in `CtProps.lean` derives the two properties from `CoordOK` for each output, which is what `ctgauss_pair_correct` and `ctgauss_pair_near` in the lean of ctgauss conclude: the output is within 1/2 + δ of its target, and is the target rounded when the target is at least δ from every half-integer, with δ = 2^-128 + 2^-148. `ymap_abs` and `ymap_sign` identify the target with the coordinate of the exact map at h = 2^-127. the two developments are not linked: `CoordOK` is a hypothesis here, K = k/6 = 2σ'² is by hand, and the ctgauss theorems take the integer facts about the C code from cbmc.

`CkdDraw.lean` and `CkdGrid.lean` join this to `hd_ckd`. a coin of the game is P grid points of the punctured disc, uniform and independent, and the masks are γ' of the sampler's P outputs. `hd_ckd_draw` is for any sampler whose law has Σ P²/Q ≤ 1 + 2^-178 and `hd_ckd_grid` is for the sampler of `pair_bound` with ns·P ≤ 1152·2^20: the chance of a forgery against this signer is at most the bound of `hd_ckd` in which the MSIS term and the two Hint-MLWE terms are chances with the masks drawn from the ideal weights (`mixQ`, `Qid`), with the first taken as `sharp x` = x + 2^-73·√x (`signer_sharp` in `ChiSharp.lean`, `draw_via_sharp` in `DrawSharp.lean`) and 2·2^-74 added to the difference, and in which the chance of one commitment is `sharp μ` for μ a bound on that chance under the ideal weights. the ideal weights are those of the exact map on the box of `pair_bound`, so they sum to at most 1 and not to 1. μ is a hypothesis.

`Redraw.lean` and `CkdLoop.lean` add the loop that redraws a rejected attempt. an attempt is a uniform point of the box [-2^127, 2^127)², which is the 32 bytes `ctgauss_from_stream` reads, and it is accepted if it lies in the punctured disc. a coin of a pair is R attempts and the pair is the sampler's output on the first accepted one, or a fixed cell d if all R are rejected. `fib_eq`: every point of the disc is the first accepted attempt of the same number of coins, since exchanging two accepted points permutes the coins. `none_card` and `rej_grid`: all R are rejected on rej^R coins and rej is at most a quarter of the box. `loop_runs` counts an event of a game with ns·P loops against the event with ns·P uniform draws when the two agree wherever every loop accepts. `hd_ckd_loop`: with coins P loops, the chance of a forgery is at most the bound of `hd_ckd_grid` plus ns·P·(1/4)^R. the code's loop has no cap on the attempts and the game's has R.

`Joint.lean` puts the three joins in one statement. the game is `runC` against `AdvH`, the account's material is the hardened hash at the points of a uniform secret κ, and a signature's masks are γ' of P pairs each drawn by the loop on the grid. `hd_all`: the chance that the adversary forges or the run does not end with `InvC` is at most the bound of `hd_kdf` with the MSIS and Hint-MLWE terms under the ideal weights, `sharp` of the MSIS chance, 2·2^-74 on the Hint-MLWE difference and `sharp μ` for one commitment, against the adversary with one fixed table Gh0 answering its hardened queries, plus ns·P·(1/4)^R, qH/|K| and (2n + 1)·mk·n/|S|. the ideal weights are summed over a box `boxI M`, and the conclusion says that M holds every output of the sampler and that the ideal weight of one pair outside it is at most 2^-253 (`box_rest` in `PairBound.lean`, from M ≥ 19·σ + 1). over the pairs of a run the weights left out are not summed in lean. `rhs_draw` in `KdfDraw.lean` is the sampler step of `hd_ckd_draw` for any adversary of `Game.lean`, which is what lets it apply to `hd_kdf`. μ, m and mk are hypotheses of `hd_all`. `hd_all_mu` has μ bounded and `hd_all_seed` has m bounded as well.

μ. `psi_det` in `Dens.lean`: the inverse of the polar map has a derivative of determinant −exp(−|y|²/2w)/2w away from 0, so `pre_le` puts the part of the disc sent into a set S at area at most that of S over 2w, and `Qid_le` puts the ideal weight of one cell at 1/(2πw) at most. `Res.lean`: at most 2P residues round to one value (`rnd1_fibre`), the integers of [−H, H] with a residue in a set U are at most |U| when 2H + 1 ≤ q (`res_count`), and the cells outside the box of half side H weigh at most 4·exp(−H²/2w)/π (`far_weight`), so the pairs that two rounded coefficients leave to one pair of the mask weigh at most `rhoMu` = (2P)²/(2πw) + 4·exp(−H²/2w)/π (`pair_weight` in `MuRnd.lean`). `mu_split` in `Mu.lean`: with each draw of one block held to a set of weight at most ρ that depends on the other block, the weight of all such draws is at most ρ to the size of the block. `mu_le`: for a mask whose pairs are indexed by Ja ⊕ Jb, with the pairs of Ja giving any first part and each pair of Jb giving two coefficients of the second, the weight of the draws with one rounded commitment is at most `rhoMu` to the size of Jb. `hd_all_mu` in `Joint.lean` is `hd_all` for such a mask with μ replaced by that. `rhoMu_tpow2`: at νw 19 with H = 2^27 and 2^41 − 1 ≤ w ≤ 2^41, which holds for the sampler's w = σw² − 1/12 at σw² = 2^41, it is at most 1/12, so with the 640 pairs of the second part μ ≤ 12^-640 < 2^-2294. `layE` is one such layout of the second part. the layout of `sign.cpp` is not compared with it in lean.

m and mk. `Seed.lean` takes a seed to be the sampler's inputs for the tweak: seeds are sent to draws indexed by Ta ⊕ Tb with at most cS seeds on one, the pairs of Ta give the first part of the tweak and each pair of Tb gives two coefficients of the second. `law_set`: with Σ P²/Q ≤ 1 + ε the chance that the sampler's output lies in a set is at most √((1 + ε)·ρ) for ρ the set's ideal weight, so the chance of a pair with two given residues mod q is at most √((1 + 2^-178)·`rhoKey`) with `rhoKey` = 1/(2πw) + 4·exp(−H²/2w)/π (`res_law`). `seed_count` counts the seeds whose tweak gives one key with `split_count`, which is `mu_split` at uniform weights, and `hm_seed` is that in the form of the hypothesis on m: m = `mSeed` = ⌊cS·|Ω|^(|Ta| + |Tb|)·ρ^|Tb|⌋. `hmk_cc`: if the node key gives a part cc of the seed, mk is the most seeds with one value of cc. `hd_all_seed` in `Joint.lean` is `hd_all_mu` with m replaced by `mSeed` and the hypothesis on mk by that one. `rhoKey_tpow2`: with H = 2^27 and 2^12 − 1 ≤ w ≤ 2^12, which holds for w = σt² − 1/12 at σt² = 2^12, the chance for a pair is at most 1/128, so with 640 pairs m ≤ cS·|Ω|^P·2^-4480. not in lean: every seed's tweak is within the bounds by hypothesis, so S is the seeds within the bounds and cS·|Ω|^P/|S| is one over the chance that a tweak is within them, and SHAKE256's output serving as those inputs. in the code the inputs of a tweak are SHAKE256(ρ ‖ 0x01) for a 32-byte ρ, so two tweaks agree with chance at least 2^-256 there, and that step is not modelled.

the signer's retry. the game's signer has no norm check and the code's signs again with fresh coins when the check fails. `Retry.lean`: `failC` says some signature the run of `runC` gives fails a predicate `acc`, and `runC_retry` says two systems that differ in the signer and its coins, and agree on a signature whenever the first one's passes `acc`, give the same run unless `failC`. `retry` signs with the first of R + 1 coins whose signature passes and `retry_first` is that agreement for it. `fail_count`: over ns uniform coins, with at most pc coins failing for any handle and message and at most ns signatures, `failC` holds on at most a pc·ns/|Coin| fraction, by `avoid_count`. so a game whose signer checks and retries differs from the game of `hd_all` by at most ns times the chance that one honest signature fails. `RetryPr.lean` and `hd_all_retry` in `Joint.lean` make that one inequality: for a signer that checks with any predicate `acc` and has Rr more attempts, whose coins are any function of the first attempts' draws and of other randomness, the chance that the adversary forges or the run does not end with `InvC`, which is the event of `hd_all_seed`, is at most the bound of `hd_all_seed` plus pc·ns over the number of draws of one mask, where pc bounds the draws whose first signature fails `acc` for every oracle, account key, handle and message. not done: pc itself. `tailbound.md` and its script give 2^-129 a signature for a key within thresholds that are measured, and the hypothesis asks it of every key and every handle.

the 128-bit code is the `wide-inputs` branch of ctgauss at 9a0efab. on it: 0 mismatches against mpmath at 640 bits on 1M attempts over both limb sizes, valgrind clean for gcc 13 and clang 18, binsec secure on all 20 builds at every lg σ², and ctgauss's cbmc, z3, cvc5 and lean proofs rerun at the new widths, which give memory safety, exact integer primitives and the correct rounding outside 2^-128 + 2^-148 of a half-integer. in the signer on pow2, 40/40 signatures at depths 0 to 3 and 8/8 at depths up to 7000 verify in `verify.cpp`, valgrind `ct` reports nothing, and `binsec/run.sh` gives the same 24 secure and the failing control. signing takes about 80 ms with gcc and 46 ms with clang on the laptop with other jobs running, against 38 and 28 with 64-bit inputs.

## working set

`RG_SET=tpow2` is the tight verifier bound on ctgauss's widths: σt² = 2^12, σw² = 2^41, νt 16, νw 19, q 531628033, a challenge of weight 39 and the bound 1.26 times the root mean square norm of an honest signature at depth 1000. νw is 19 where the tight set has 20, since at 20 with these widths msis falls to 438 blocks.

the challenge is ml-dsa-44's: weight 39 with eight bytes of signs, which is SampleInBall of fips 204 on the 32 byte hash, so the challenge set is 2^192.8 where weight 23 had 2^131.1 and a search for a challenge that fits its own hash takes the square root of that in quantum queries. the weight multiplies the key rounding in the msis bound, and νt went from 17 to 16 to pay for it, which is 160 bytes of key and takes msis from 440 blocks to 443 where weight 39 at νt 17 gives 425. the seed of A is 32 bytes where it was 16, as ml-dsa's is. the key is five pushes on the stack where it was four.

    $ RG_SET=tpow2 python3 toy.py emit 6 tpow2/params.h tpow2/vectors.txt
    $ g++ -O2 -DRG_PARAMS='"tpow2/params.h"' -o verify verify.cpp && ./verify tpow2/vectors.txt
    54 vectors, 6 valid, 0 mismatches
    $ cc -O2 -c ctgauss/ctgauss.c && g++ -O2 -DRG_PARAMS='"tpow2/params.h"' -o sign sign.cpp ctgauss.o

`estimate.py` gives key 549 blocks (160 bits), hints 464 (135) and msis 443 (129), with B_MSIS/q 0.574. the key is 2144 bytes and the signature 3556 at the mean with deviation 5.0, padded to 3656, so a spend is 5800 bytes against 6056 for pow2. `RG_SET=tpow2 python3 -I tailbound.py` proves the norm check fails with chance at most 2^-141.8 and the padding at most 2^-80.5, for a key within thresholds that 400 of 400 keys met at depths 0 and 1000 (`tailbound.py keys 400`). the thresholds on e plus the rounding error are the tight set's, since νt 16 with νw 19 is its ratio. 240/240 signatures from `sign.cpp` at depths 0 to 3 verify in `verify.cpp` and in `toy.py`, with the norm at 0.79 of the bound. over 2M samples of each width the deviations are 1.0004 and 1.0002 of their targets. valgrind `ct` reports nothing.

the upstream estimator at 6876cd0 (`upstream/sets-tpow2.json`, `upstream/out-tpow2.txt`) gives usvp 549 and 464, bdd 539 and 454 which is 132.6 bits for the hints, and SIS 442. `SET=tpow2 binsec/run.sh` gives 24 secure and the failing control (`binsec/matrix-tpow2.txt`). 8/8 signatures at depths 0 to 7000 in steps of 1000 verify in `verify.cpp` and `toy.py` with the norm at 0.820 of the bound at most.

the two sets below were made beside tpow2 as it was at weight 23, νt 17 and a 16 byte seed, with key 1968, msis 440 and hints 467 after bdd, and their comparisons are with that.

`RG_SET=tq30` is tpow2 at q = 1053818881, νt 18 and νw 20, which the search of `capcost.py` puts 142 bytes under tpow2 by entropy. it is not the working set. `RG_SET=tq30 python3 -I tailbound.py` needs the factor 1.40 on the verifier's bound for a proved chance of 2^-131.7 that the norm check fails, where tpow2 has 1.26, and at 1.40 `estimate.py` gives msis 437 blocks which is 127.6 bits. the signature pads to 3576 bytes for 2^-82.8, so a spend is 5544 bytes which is 80 under tpow2. the upstream estimator at 6876cd0 and the factor 1.26 (`upstream/sets-tq30.json`, `upstream/out-tq30.txt`) gives usvp 515 and 449, bdd 504 and 440 which is 128.5 bits for the hints where tpow2 has 136, and SIS 439. 4/4 vectors of `toy.py` verify in `verify.cpp`, and `sign.cpp` was not run on it.

`RG_SET=tm8` is tpow2 with k 6, σt² = 2^14 and νw 20 at the same q, for margin on msis. it is not the working set. the key is 2352 bytes where tpow2 has 1968 and the signature is 3656 for both. `estimate.py` at depth 31 charged as 961 gives msis 565 blocks which is 165.0 bits where tpow2 has 440 and 128.5, and hints less the bdd blocks 478 which is 139.6 bits where tpow2 has 467 and 136.4, with B_MSIS/q 0.70. `RG_SET=tm8 python3 -I tailbound.py` gives a proved chance of 2^-85.2 that the norm check fails at the factor 1.26 and 2^-128 at 1.30, and 2^-79.5 that a signature does not fit 3656 bytes. its key thresholds are tpow2's scaled to the widths and not measured on keys, and no vectors, c++ or lean are at this set.

`fuzz.py` is a verifier from bytes written on `toy.py`, and it mutates valid signatures and has `verify.cpp` match its verdicts. the mutations are bit and byte flips in the signature, its padding, the digest and each part of the key, changed lengths, and re-encoded signatures with a coefficient moved by one, negated, swapped, given as a negative zero, put at or one past the unary limit, or moved by q.

    $ ./sign vec 240 3 1 v.txt full.txt
    $ RG_SET=tpow2 python3 fuzz.py v.txt 100 7 out.txt && ./verify out.txt
    24000 cases, 1887 accepted

`verify.cpp` agreed on all of them. the accepted ones are 1814 unchanged signatures, 5 where the mutation drew the byte or the length already there, 59 swaps of equal coefficients and 9 keys with the low bit of a rounded coefficient flipped. at weight 23 two runs of 120000 cases agreed with 9295 accepted.

## tail

`tailbound.md` bounds the chance that an honest signature of the tight set fails the norm check or the padding, over the signing coins, for a key within six thresholds that 400 of 400 keys met at depths 0 and 1000. at the tight set's 1.15 and 3480 bytes the proof gives 2^-9.7 and 2^-4.6. at 1.244 and 3520 bytes it gives 2^-64 and 2^-68.8, the spend is 5488 bytes, and `estimate.py` puts msis at 128 bits against 129. `proved/` holds that set:

    $ RG_SET=tight RG_TIGHT=1.244 RG_SIGLEN=3520 python3 toy.py emit 6 proved/params.h proved/vectors.txt
    $ g++ -O2 -DRG_PARAMS='"proved/params.h"' -o verify verify.cpp && ./verify proved/vectors.txt
    54 vectors, 6 valid, 0 mismatches

a failed check costs the signer a retry. if the rounding error of A·r − c·x is taken uniform, which is a model and not proved, 1.15 gives 2^-54. any signature that passes the norm check encodes in 3613 bytes.

`toy.py 22 10 100` gives 22/22 at depths 0 to 1000. the residual line evaluates both sides of `raccoon_residual` on each signature made under a rerandomized key. the largest norm is 0.40 of B2,z, so table 2's bound for the verifier is loose here and a tighter one would lower B_MSIS. `verifyK_iff` in Thm3.lean says a verifier given the rounded key and an identifier of the full key is `verify` with the hash keyed by the identifier.

the ml-dsa-44 line is calibration: its specification gives block 423. the upstream lattice estimator (malb/lattice-estimator at 6876cd0, sage in a container with no network) was run on the three sets from `upstream/sets.json` by `upstream/run.py`, with its output in `upstream/out.txt`. its usvp block sizes are 491, 440 for the first set's key and hints and 523, 466 for the other two, against 491, 440, 523, 467 here, and its SIS block sizes are 440, 440 and 437 against 441, 440 and 438. bdd is its best attack on MLWE at blocks 481, 431, 512 and 457 with a final sieve in dimension 513, 462, 546 and 490, dual is at 503, 449, 536 and 477, and dual hybrid costs more than dual. in its default cost model every attack is at 2^152 or more. at 0.292 a block, bdd's 431 on the first set's hints is 126 bits where usvp's 440 is 128. the tight and proved sets are at 457 there, which is 133 bits, so the first set is the only one under 128 by that count.

`estimate.py`'s search now takes 10 blocks off the hint estimate before comparing it with the target. with table 2's bound it gives N 256, k 5, ℓ 4, q about 2^29, νt 15, νw 18, and `RG_SET=margin` selects it in `toy.py` with the prime 536608769. the estimator (`upstream/sets-margin.json`, `upstream/out-margin.txt`) gives usvp 522 and 466, bdd 512 and 457 which is 133 bits, and SIS 440. 40/40 signatures verify at depths 0 to 1000 with the norm at 0.51 of the bound. encoded with two low bits for h the signature is 3689 bytes at the mean with deviation 6.1, padded to 3752, so the key is 2288 bytes and a spend is 6040. `RG_SET=margin python3 -I tailbound.py` proves the padding fails with chance at most 2^-89.3 and the norm check at most 2^-2493, for a key within the thresholds that 400 of 400 keys met at depths 0 and 1000. 54 vectors and 0 mismatches in `verify.cpp`, and 120/120 from `sign.cpp` verify in both verifiers. not done: the estimator's SIS call is the euclidean lattice attack only. the search uses q = 2^b + 1 as a stand-in, and only the 2^20 candidate has been redone with a prime. σt is table 2's minimum where the reference code takes 2^7. B_H-MLWE is table 2's formula as printed. the cap counts every signature under one base key, across all keys derived from it. the toy signer uses floating-point gaussians and python's random and is not constant time, `sign.cpp` below is the one that is. the verifier is not in the node, and the weight of 8 is a constant in `params.h` that no node reads.
