# whether the linear-loss reduction reaches our parameters

`notes/qrom.md` ends by assuming SelfTargetMSIS against a quantum adversary, since the last step of `hd_all_retry_st` leaves a solver that asks H in superposition and nothing in the chain discharges it. eprint 2026/3637 (liu) gives a reduction from exactly that problem to decisional MLWE in the qrom with a loss linear in the adversary's success probability, where the forking lemma and the earlier jackson, miller and wang route both lose a square. this note asks whether it reaches our numbers. it does not, and the reason is the query factor rather than anything about our parameters. `selftarget.py` computes everything below.

## we fit the statement

their definition 1 places the identity in fixed columns of F, samples the other columns uniformly, takes the response in a set contained in an l_p ball, and reads the challenge off a public map of the response. our verification is A·z + u − c·t = w, so F is [A | I | −t] with the response (z, u, c) and the challenge in the last coordinate, which is their definition 2 with an empty tag and p = 2. the set may impose block constraints beyond the ball, so a verifier that also checks coordinates is allowed. their corollary 2 needs q ≡ 1 mod 2n and ours is 531628033 ≡ 1 mod 512.

the public key column is not uniform, so the reduction wants it replaced first. our chain already moves the key, at `hd_le_hmlwe_st`, though to a Hint-MLWE instance rather than to the uniform-secret, gaussian-error instance of their definition 7. whether those compose is not checked here.

## the radius is the parameter their condition rewards

the loss of their theorem 2 is K = exp(Λ), with Λ of their (15) proportional to r² for r = B/q and B the euclidean radius of the response. our bound is already euclidean, and `toy.py` gives B/q = 0.420 against dilithium-2's 0.77, so at equal width our exponent is 0.30 of theirs. this is the whole of the advantage our parameters bring, and their abstract's condition that q/(Bσ) be O(1) rather than growing is met.

their σ is the theta convention of their (6), p(j) proportional to exp(−πj²/σ²), so the deviation that a lattice estimate wants is not σ. conflating the two moves the answer by orders of magnitude. as a check on (6) and (15), `selftarget.py` reproduces their table 2 row for dilithium-2, K = 2^14.409312 at s = 0.413218, at r = 0.7695, where the naive radius sqrt(n·ℓ)·γ₁/q is 0.7507. the remaining 2.5% is where their section 7.2 bounds an adaptively chosen response.

## it does not reach our numbers

K rises steeply in the width while the auxiliary instance needs width to be hard at our modulus:

| s | log2 K | auxiliary mlwe |
|---|---|---|
| 0.28 | 1.7 | 98.4 bits |
| 0.59 | 12.6 | 108.3 |
| 0.80 | 40.2 | 112.7 |
| 1.20 | 203.5 | 119.1 |
| 1.99 | 1569.8 | 127.6 |

a 128-bit auxiliary instance costs 2^1570. K is not the binding constraint either, since their corollary 2 carries (2Q+1)², which is 2^130 at 2^64 queries, so the bound says nothing even at K = 1. the linear loss of the title is in ε and not in Q, and the query factor is the usual measure-and-reprogram one.

## what this changes

the assumption at the end of `notes/qrom.md` can be stated as decisional MLWE instead of SelfTargetMSIS, asymptotically. the parameters still rest on assuming SelfTargetMSIS directly, which is where the dilithium specification also rests, and the estimate of 490 blocks at half the bound is unchanged.

## not checked

whether the Hint-MLWE hop composes with their definition 7; whether our accept set admits the efficient coherent membership test their definition 1 requires; their section 7 adaptive radius argument, read only in outline; and pretzel, eprint 2026/2970, which they compare against throughout and to whose budget their table is calibrated.
