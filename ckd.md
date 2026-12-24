# derivation by path

derives every non-hardened descendant of an account key in one tweak from that key, with the tweak a hash of the account's chain code, its key identifier and the whole path, so a child is always one step from its base key, which is the game `hd_final2` is about. a hardened child is a new key from a seed and starts its own account. `sign.cpp` and `ckd.py` implement it at the tpow2 set and `Ckd.lean` has the statement. not read by anyone else, and the scheme is not a standard.

## nodes

a private node is seedA (16 bytes, the seed of the matrix A), kseed (32) and a chain code cc (32). its key is `keygen(seedA, kseed)` of `sign.cpp`: (s, e) from the stream SHAKE256(kseed ‖ 00) and t = A·s + e. its identifier is tr = SHAKE256(seedA ‖ t)[0:32] with t at four bytes a coefficient, as the signer already hashes it.

    master(seed)       seedA ‖ kseed ‖ cc = SHAKE256(seed ‖ 10)[0:80]
    hardened(node, i)  kseed' ‖ cc' = SHAKE256(kseed ‖ cc ‖ le32(i) ‖ 11)[0:64], seedA kept

the extended public key of a node is seedA ‖ cc ‖ t with t at 29 bits a coefficient, 4688 bytes. it carries the full t and not the rounded key of 1968 bytes that goes on chain, since a child is t plus a tweak and the rounding drops 17 bits a coefficient. a decoder rejects a coefficient at or above q.

## a child at a path

a path is 1 to 255 indices of 32 bits. for counter 0, 1, ...

    ρ        = SHAKE256(cc ‖ tr ‖ u8(d) ‖ le32(i_1) ‖ ... ‖ le32(i_d) ‖ le32(counter) ‖ 12)[0:32]
    (s', e') = ℓ then k polynomials of rounded gaussians of width σt from the stream SHAKE256(ρ ‖ 01)

and the first counter with ‖s'‖² ≤ 7553500 and ‖e'‖² ≤ 8934139 is taken. then

    public   t_p = t + A·s' + e'
    private  s_p = s + s'

the two bounds are `RG_BS2` and `RG_BE2` in `params.h`, which are (c·σt)²·d for d = 1024 and 1280 with c = `tail_factor(d, σt)` of `estimate.py`, 1.342 and 1.305. `rounded_gaussian_tail` in `Tail.lean` puts the chance that a tweak of exact rounded gaussians is over either at 2^-148 or less, so the counter is 0 in practice. the bounds are there because `hd_ckd` asks that every tweak is within them, and then has no tail term.

the on-chain key of the child is the rounded t_p with tr of t_p, as `enc_key` writes it. a child has no chain code and is not a parent: m/44'/3'/0'/1/5 is the account m/44'/3'/0' at the path (1, 5), and (1) alone is another child of the same account. the account key itself does not sign.

## what lean has

`Ckd.lean`, on top of `Ext.lean`:

`ckd_pub_priv`: t + A·s' + e' for t = A·s + e is A·(s + s') + (e + e'), so the public side's key is the key of the private side's secret. `ckd_sign_commit`: a signature made with s + s' passes the hash check of `verify` under that key. whether it passes the norm check is `tailbound.md`.

`AdvK` is an adversary that asks the hash, asks for the tweak of a path, asks for a signature under a path and stops with a message, a path and a signature. `runK` is its game with the derivation hash sampled lazily: the first use of a path draws the next of n uniform seeds and later uses of that path repeat it. `flat` turns an `AdvK` into the `Adv` of `Game.lean` by keeping the table of paths, `runK_flat` proves the two games are the same run, and `flat_fits`, `flat_asks` and `flat_signs` carry the query bounds over. `hd_ckd` is then `hd_final2` for `runK`: for an adversary that names a path at most n0 times, asks the hash qh times and for ns signatures, with every tweak within bs and be,

    Pr[forgery under a path] ≤ (qh+ns+1)/|C| + √((qh+ns+1)·Pr[ext2 solves msis at a uniform key]) + Adv_hint-mlwe
                               + ((ns + 2·qh + 1)·mc·ns)/|Coin| + (qh·m·n + 2·(n+1)·m·n)/|S|

with n = n0 + 1, the terms as in `hd_final2` and no term for a large tweak. S is the set of seeds whose tweak is within the bounds, which is what taking the first good counter samples from.

    $ lake build
    info: Ckd.lean:354:0: 'runK_flat' depends on axioms: [propext, choice, Quot.sound]
    info: Ckd.lean:355:0: 'ckd_pub_priv' depends on axioms: [propext]
    info: Ckd.lean:356:0: 'ckd_sign_commit' depends on axioms: [propext]
    info: Ckd.lean:357:0: 'hd_ckd' depends on axioms: [propext, choice, Quot.sound]
    Build completed successfully (18601 jobs).

## the code

`sign hd` makes a master seed, the account m/44'/3'/0', and signs under children at paths of one to three indices. `sign pub` rebuilds each child key from the extended public key alone. `ckd.py` does both sides again with `toy.py`'s hashing and arithmetic, and shares only the sampler, through `ctgauss` as a library.

    $ cc -O2 -c ctgauss/ctgauss.c && cc -O2 -shared -fPIC -o libctgauss.so ctgauss/ctgauss.c
    $ g++ -O2 -DRG_PARAMS='"tpow2/params.h"' -o sign sign.cpp ctgauss.o
    $ g++ -O2 -DRG_PARAMS='"tpow2/params.h"' -o verify verify.cpp
    $ ./sign hd 300 v.txt side.txt && ./verify v.txt && ./sign pub side.txt > pub.txt
    300 vectors, 300 valid, 0 mismatches
    $ RG_SET=tpow2 python3 ckd.py side.txt v.txt pub.txt
    account key from the master seed is the one in side: True
    300 paths: 300 keys match vectors, 300 match pub, 300 signatures verify, 300 secrets fit their key and sign

the last count is `ckd.py` deriving s_p from the private side, checking t_p − A·s_p is short and signing a second message with s_p that verifies under the t_p it got from the public side. with the bounds lowered to 4194400 and 5243000 in both programs, which rejects about three tweaks in four, 30 of 30 keys still match and 22 of them are at a counter above 0. `tpow2/hd-vectors.txt` and `tpow2/hd-side.txt` are 12 vectors from `RG_SEED=ckd ./sign hd 12`.

## what this does not do

- a child of a child. the theorem is for one tweak from a base key, so a non-hardened node cannot hand out an extended key for its own subtree, and whoever holds the account's extended public key derives every path under it. a subtree to give away is a hardened child. figure 7's chain of steps would need a game where a tweak is added to an earlier child, which `Game.lean` does not have.
- the extended public key with one child secret gives the account secret, s = s_p − s', as in bip32.
- the derivation hash is a random oracle sampled lazily in `runK`. the step from a function oracle to that is `lazy_count` in `Lazy.lean` for a hash-only algorithm and is not carried through this game. the adversary's own queries to it under other chain codes or identifiers are not modelled, and neither is SHAKE256 serving as both it and the signer's hash. the inputs of the uses differ in length or in the last byte.
- m, the number of seeds whose tweak gives one key, is a hypothesis. it is 1 if no two seeds give the same (s', e') up to the kernel of the map to the key, which is not proved for SHAKE256.
- the forgery's message must not have been signed under any path. a wallet signs a digest that commits to the key, and the signer hashes tr of the child key, but the statement does not use either.
- the cap of 2^20 signatures counts every signature under one account, across its children.
- B_MSIS in `estimate.py` still charges for a chain of 1000 tweaks where this uses one. not retuned.
- that children cannot be linked without the chain code is not claimed.
- hardened derivation is a hash and has no statement here.
- the sampler is `ctgauss` and not an exact rounded gaussian, see `sampler-distance.md`, so 2^-148 is for the exact one.
