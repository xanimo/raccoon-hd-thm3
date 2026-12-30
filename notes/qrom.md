# the chain without forking against a quantum adversary

this is a written argument and nothing in it is checked by lean. it walks the hops of `hd_all_retry_st` in `lean/St.lean` and says for each whether it holds when the adversary asks the hash oracles in superposition, what replaces it where it does not, and how large the replacement is at 2^20 signatures and 2^64 hash queries. the signing oracle, the derivation requests and the hardened requests stay classical, as they do in every quantum treatment of fiat-shamir signatures, so the asked list, the issued handles and the freshness condition of the game are classical objects and nothing about them changes.

the lean statements quantify over an adversary that is a classical tree of queries, so a superposition query is not an object of their type and none of what follows can be stated against them as they are. stating the reprogramming bound below as a hypothesis would only assume the conclusion, so it is not in lean.

## the hops

the real game signs with c = H(t, μ, w) for the signer's own commitment w. the first hop moves each signature's challenge to a fresh value programmed into H at (t, μ, w), which is `prog_real_le` in `Prog.lean` classically at a cost of (ns² + (2·qh + 1)·ns)·sharp(μ) in the joined statement. this is the hop that does not carry over, since a classical count of the queries that reach the programmed point has no meaning for a superposition query. its replacement is theorem 4.1 of grilo, hövelmanns, hülsing and majenz, which bounds exactly this change for a fiat-shamir signer whose message is chosen by the adversary and whose commitment has maximum probability p_max:

    (3·qs/2)·sqrt((qH + qs + 1)·p_max)

their proposition 2 is the general form with R reprogrammings, and theorem 2.1 is the adaptive form with p_max taken in expectation. the position reprogrammed is (w, m) with w drawn by the signer and m fixed by the adversary, which is our (t, enc μ none, w) with t fixed. our p_max is the chance of one rounded commitment, which `rhoMu_tpow2` and `mu_le` put at μ ≤ 2^-2294 for the ideal masks and sharp(μ) = μ + 2^-73·sqrt(μ) ≈ 2^-1220 for the sampler. the term is then about 2^-557 where the classical count gave 2^-1135, so it is negligible either way.

the second hop writes the signature from (c, c·s + r, c·e + e2) and recomputes the commitment from them, which is `runH_eq` and `hint_pre`. it is an equality of the signer's outputs for every value of the coins and the challenges, so it holds against any adversary, quantum or not, and costs nothing.

the third hop replaces the key t = A·s + e by a uniform u while the signer still answers from the samples. its cost is the advantage of a distinguisher that runs the adversary with the simulated oracles and outputs the forgery event, which is a Hint-MLWE advantage with ns hints. the distinguisher simulates H for a quantum adversary with a 2q-wise independent function in place of a random one, which zhandry showed no q-query algorithm can tell apart, so the hop holds with Hint-MLWE assumed against quantum distinguishers and its cost is unchanged.

the last step is `hintEv_st`: under the uniform key the forgery event gives (z, u') with A·z + u' − c·u = up w and c = H(u, enc μ (some pk), w), which is a SelfTargetMSIS solution for [A | I | −u]. the solver samples (s, e) itself to answer signatures from hints, since the hints do not depend on u, so it is a plain SelfTargetMSIS solver that asks H in superposition. as far as i know the dilithium specification assumes SelfTargetMSIS directly at this point and gives no quantum reduction from MSIS, and that is the assumption here too. i have not checked the specification for that tonight.

## derivation

a child's hash query is answered by the base oracle at enc m (some pk) where pk is the child's key, with enc injective. for a quantum query this is the unitary |x, y⟩ to |x, y ⊕ H(enc x)⟩, which takes one query to H with enc computed into a work register and uncomputed after, so the redirection is exact and costs nothing as long as enc is computable, which it is since it is the pair of the message and the key.

the tweaks are values of the derivation hash, and the reduction must know them classically to compute the keys it issues. it can sample that hash as a 2q-wise independent function and read its values, by the same result of zhandry, so issuing keys is unchanged.

## terms that count queries

three terms of the joined bound count hash queries and are union bounds over them, and those are the ones whose form changes. none is restated, so the forms below are the ones i would expect from the standard search and collision bounds and are not derived here.

the seed term 3·(qh + n + 1)·m·n/|S| charges a fresh tweak for hitting a key, with m/|S| at most about 2^-4480 by `rhoKey_tpow2`. a search bound squares the query factor at most, which leaves it near 2^-4330.

the hardened term qH/|K| is a guess at a 32-byte secret, 2^-192 classically. a quantum search makes it about qH²/|K|, which is 2^-128.

the walk term (2n + 1)·mk·n/|S| counts runs in which a key the wallet derives is not one the game issued, with mk/|S| = 2^-256 for a 32-byte chain code. n there bounds the `kdf` requests of `AdvC`, which the game answers from an oracle the adversary cannot evaluate itself. the model instance takes n = 2^20, but a holder of an extended public key evaluates the derivation hash offline, so n should be the hash budget, which holds classically too, and then the term is 2^-127 classically and of the order n³·2^-256 = 2^-64 under a quantum collision bound. this is the largest quantum term. it is the same size as the collision term of the four 32-byte hashed values the statement already leaves out (`ckd.md`), which goes from (uses)²/2^257 = 2^-129 to about 2^-64. both are a quantum collision search on a 256-bit output, which is how NIST defines level 2, and ML-DSA-44 has a 32-byte challenge seed with the same property.

## the bound

with these replacements the chance that a quantum adversary forges or ends the run outside the invariant is at most a SelfTargetMSIS term, a Hint-MLWE term with 2^20 hints, 2^-74 for the sampler, about 2^-557 for reprogramming, about 2^-64 for the walk and the short hashed values, 2^-128 for the hardened secret, and the remaining terms of `hd_all_retry_st` that count no queries, which are unchanged. no square root or forking factor enters. estimating the first term as MSIS at the bound of `hintEv_st` gives 490 blocks, which is 129.8 bits at 0.265 a block.

## what this does not settle

it is not checked, and the steps most likely to be wrong are the ones that say a hop is unchanged: that the distinguisher of the third hop and the solver of the last step can simulate every oracle the adversary asks, including the hardened hash and the table `Gh0` of the joined statement, which i have not gone through for a quantum adversary. the forms given for the three query-counting terms are expected forms and not derived. SelfTargetMSIS and Hint-MLWE are assumed against quantum adversaries and neither has a quantum reduction from MSIS or MLWE here. the theorem numbers are from the arxiv version of the reprogramming paper, https://arxiv.org/abs/2010.15103, which is ASIACRYPT 2021 and eprint 2020/1361.
