# derivation by path

derives a non-hardened child from its parent's extended key by one tweak, with the tweak and the child's chain code a hash of the parent's chain code, the parent's key identifier and the index, so a path is a chain of steps as in bip32 and any node's extended public key gives the public keys of its subtree. a key is at most 31 tweaks from the seed node it descends from, which is the depth cap D of `hd_ckd`. a hardened child is a new seed node, hashed from its parent's secret. `sign.cpp` and `ckd.py` implement it at the tpow2 set and `Ckd.lean` has the statement. not read by anyone else, and the scheme is not a standard.

status: `henc` is now plain injectivity of a pairing `enc : Msg → Option M → MsgB` of a game message and an optional key into a base message. the base messages are a second finite type, `enc m none` is the game message as a base message and `enc m (some v)` is the pair of m and the key v. the signer of the game signs `enc μ none`, the reduction asks the base signer for `enc μ (some (pk ρ))` and `redir` of `Redir.lean` swaps the two queries, so it is its own inverse (`redir_involutive`). `Msg × Option M` with `Prod.mk` meets `henc` with finitely many base messages (`enc_model`). before this `henc` paired a message and a handle into a message with the messages finite, which left room for one handle or for no message, and until the handles were allowed to be infinite the statements also took `[Fintype Rho]` with `hlvl`, so every statement from `hd_final` to `hd_all_retry` held of nothing. `HandleModel.lean` is a model of the handle hypotheses and `Tpow2.lean` proves the arithmetic side conditions at the tpow2 set. `Model.lean` applies `hd_all_retry` to one instance, so its hypotheses hold together: two messages, two seeds, two challenges and infinitely many handles over Z_5[x]/(x^2+1), with rounding to the nearest integer as the sampler. that instance has one mask pair and one tweak pair, both in the error part, the identity as the matrix and an adversary that asks one signature. its secret is non-zero and the retry has one further attempt. the secret parts of masks and tweaks are 0 and every signature is accepted, so it says nothing about hypotheses that only bind when those are present. the sampler costs 2·2^-74 once, on the Hint-MLWE difference. under the square root and on the chance of one commitment an ideal chance x is taken as x + 2^-73·√x, so those terms have no floor. before this 2^-74 was added in both places and the right-hand side was at least 2^-27 at 2^20 signatures.

## nodes

a seed node is seedA (32 bytes, the seed of the matrix A), kseed (32) and a chain code cc (32). its key is `keygen(seedA, kseed)` of `sign.cpp`: (s, e) from the stream SHAKE256(kseed ‖ 00) and t = A·s + e. the identifier of a key is tr = SHAKE256(seedA ‖ t)[0:32] with t at four bytes a coefficient, as the signer already hashes it.

    master(seed)       seedA ‖ kseed ‖ cc = SHAKE256(seed ‖ 10)[0:96]
    hardened(node, i)  kseed' ‖ cc' = SHAKE256(kseed ‖ cc ‖ le32(i + 2^31) ‖ 11)[0:64], seedA kept

an index is 32 bits and is hardened if bit 31 is set, as in bip32. a node that is not a seed node has a secret s and no kseed, and its hardened child is a seed node under the same seedA with

    hardened(node, i)  kseed' ‖ cc' = SHAKE256(s ‖ cc ‖ le32(i + 2^31) ‖ 13)[0:64]

where s is ℓ·N coefficients of eight bytes, little-endian and two's complement.

the extended public key of a node is seedA ‖ cc ‖ depth ‖ t with depth one byte and t at 29 bits a coefficient, 4705 bytes. depth is the number of tweaks since the seed node and is 0 for a seed node. it carries the full t and not the rounded key of 2144 bytes that goes on chain, since a child is t plus a tweak and the rounding drops 16 bits a coefficient. a decoder rejects a depth above 31 and a coefficient at or above q.

## a child

for a parent (cc, depth, t) with identifier tr, an index i below 2^31 and counter 0, 1, ...

    ρ ‖ cc'  = SHAKE256(cc ‖ tr ‖ le32(i) ‖ le32(counter) ‖ 12)[0:64]
    (s', e') = ℓ then k polynomials of rounded gaussians of width σt from the stream SHAKE256(ρ ‖ 01)

and the first counter with ‖s'‖² ≤ 7553500 and ‖e'‖² ≤ 8934139 is taken. then

    public   t' = t + A·s' + e', with cc' and depth + 1
    private  s_child = s + s'

and a node at depth 31 has no child by this step. the two bounds are `RG_BS2` and `RG_BE2` in `params.h`, which are (c·σt)²·d for d = 1024 and 1280 with c = `tail_factor(d, σt)` of `estimate.py`, 1.342 and 1.305. `rounded_gaussian_tail` in `Tail.lean` puts the chance that a tweak of exact rounded gaussians is over either at 2^-148 or less, so the counter is 0 in practice. the bounds are there because `hd_ckd` asks that every fresh tweak is within them, and then has no tail term.

the on-chain key of a node is the rounded t with tr of t, as `enc_key` writes it. m/44'/3'/0'/1/5 is three hardened steps from the master seed and then the child 5 of the child 1 of the account.

`capcost.py` puts the cap in the estimate:

    working set:
      D 31  B_MSIS/q 0.5943  msis block 440  key 1966 + signature 3564
      D 16  B_MSIS/q 0.5869  msis block 441  key 1966 + signature 3564
      D  8  B_MSIS/q 0.5829  msis block 441  key 1966 + signature 3564
      D  4  B_MSIS/q 0.5809  msis block 442  key 1966 + signature 3564
      D  1  B_MSIS/q 0.5794  msis block 442  key 1966 + signature 3564
    smallest spend with msis and hints at 128 bits:
      D 31  5388 bytes at q 2^30, nu_t 18, nu_w 20, msis block 440
      D  8  5388 bytes at q 2^30, nu_t 18, nu_w 20, msis block 441
      D  4  5388 bytes at q 2^30, nu_t 18, nu_w 20, msis block 441
      D  1  5388 bytes at q 2^30, nu_t 18, nu_w 20, msis block 442

so a cap below 31 moves B_MSIS/q by 0.015 at most and saves no byte of key or signature, since the tweak term is under 3% of the bound. the last four lines are at q = 2^30 + 1 which is not a modulus the code can use, and are the same at every cap.

the cap is 31 because the msis bound of the tpow2 set was sized for 1000 tweaks that add as independent gaussians, τ·√1000·(bs + be) with bs and be the roots of the two bounds, and `hd_ckd` charges a chain of D tweaks at τ·D·(bs + be), so D can be at most √1000 which is 31.6. the security estimates of the readme hold unchanged at D = 31.

## what lean has

`Ckd.lean`, on top of `Ext.lean`:

`ckd_pub_priv`: t + A·s' + e' for t = A·s + e is A·(s + s') + (e + e'), so the public side's key is the key of the private side's secret. `ckd_sign_commit`: a signature made with s + s' passes the hash check of `verify` under that key. whether it passes the norm check is `tailbound.md`.

the game of `Game.lean` has an adversary that names a handle it holds and gets a child of it: `Sys.step par ρ` for the next of n uniform seeds, with `ok` saying which parents are allowed. a handle's tweak is its parent's plus the fresh one (`hsP`, `heP`) and its level is its parent's plus one (`hlvl`). `hd_final2` is the bound for an `ok` that allows only the account and issued handles below level D.

`AdvK` is an adversary that asks the hash, asks for the handle of a path, asks for a signature under a path and stops with a message, a path and a signature. a path is a list of indices with the last step first. `runK` is its game with the derivation hash sampled lazily: the first use of a path whose parent has been derived and is below level D draws the next seed and later uses repeat it. a signature and the forgery are under the empty path, which is the account, or a derived path. `flat` turns an `AdvK` into the `Adv` of `Game.lean` by keeping the table of paths, `runK_flat` proves the two games are the same run, and `flat_fits`, `flat_asks` and `flat_signs` carry the query bounds over. `hd_ckd` is then `hd_final2` for `runK`: for an adversary that derives at most n paths, asks the hash qh times and for ns signatures, with every fresh tweak within bs and be,

    Pr[forgery under the account or a derived path] ≤ (qh+ns+1)/|C| + √((qh+ns+1)·Pr[ext2 solves msis at a uniform key]) + Adv_hint-mlwe
                                       + ((ns + 2·qh + 1)·mc·ns)/|Coin| + 3·(qh+n+1)·m·n/|S|

with the msis norm bound B + τ·D·bs + τ·D·be plus the rounding terms, and no term for a large tweak. S is the set of seeds whose tweak is within the bounds, which is what taking the first good counter samples from. m bounds the seeds that give one key under any one parent.

`Kdf.lean` keys the derivation hash as the code does. a node has a key κ, in the code its chain code and key identifier, and `AdvC` asks the hash at (κ, i) itself and gets the fresh tweak, where `AdvK` names a path and gets a handle. `runC` samples it lazily: the first query at (κ, i) draws the next seed and issues the child of the first node with key κ below level D, or of the account when no node has that key. `flatC` and `runC_flat` reduce it to the game of `Game.lean` as `flat` and `runK_flat` do, and `hd_kdf` is the bound of `hd_ckd` for `runC` with n the number of queries to the derivation hash. `InvC` says the nodes have distinct keys and every child a wallet computes from the hash's answers, starting at the account, is a handle the game issued, so the wallet's keys are among those `hd_kdf` covers. `walk_inv` proves a run ends with `InvC` unless a fresh child's key was asked earlier or is the key of the account or an earlier handle, and `walk_count` bounds those runs by (2n+1)·m·n/|S| over the seeds, for at most m seeds to a node key under one parent.

`Hard.lean` is hardened derivation in the random oracle model. a seed node's secret κ goes only into hash points that hold it: its key material, its chain code and each hardened child. the game is a tree `b ω' ys` that is given the values ys at those points and asks the hash. `hard_many`: for distinct points, the real game, where ys is the hash at the points, is won at most as often as the ideal game, where ys is uniform and independent of the hash, plus the runs in which the tree asks a point. `HA.hits_card`: a run of q queries asks a point of at most q values of κ, when a point determines its κ. `hard_seed` joins them for uniform κ that the tree does not depend on:

    Pr[real game won] ≤ Pr[ideal game won] + q/|K|

so each hardened child is a seed node with a uniform seed and chain code independent of its parent and its siblings, up to q/2^256.

`AdvK.close` is the same adversary deriving the path of its output before it stops, when that path is at most D steps, and `hd_ckd_any` is `hd_ckd` for it: the bound holds for a forgery under any path of at most D steps, derived by the adversary or not, with n the adversary's derivations plus D.

    $ lake build
    info: Ckd.lean:603:0: 'runK_flat' depends on axioms: [propext, choice, Quot.sound]
    info: Ckd.lean:604:0: 'ckd_pub_priv' depends on axioms: [propext]
    info: Ckd.lean:605:0: 'ckd_sign_commit' depends on axioms: [propext]
    info: Ckd.lean:606:0: 'hd_ckd' depends on axioms: [propext, choice, Quot.sound]
    info: Ckd.lean:607:0: 'hd_ckd_any' depends on axioms: [propext, choice, Quot.sound]
    Build completed successfully (18609 jobs).

## the code

`sign hd` makes a master seed, the account m/44'/3'/0', and signs under descendants at paths of one to three steps and, for every tenth, 31. another tenth go on with a hardened step and one more step, which `sign pub` skips. `sign pub` rebuilds each key and each extended public key from the account's extended public key alone, and checks that a node at depth 31 and a hardened index give no child. `ckd.py` does both sides again with `toy.py`'s hashing and arithmetic, and shares only the sampler, through `ctgauss` as a library. half way along each path it encodes the node's extended public key, decodes it and goes on from that.

    $ cc -O2 -c ctgauss/ctgauss.c && cc -O2 -shared -fPIC -o libctgauss.so ctgauss/ctgauss.c
    $ g++ -O2 -DRG_PARAMS='"tpow2/params.h"' -o sign sign.cpp ctgauss.o
    $ g++ -O2 -DRG_PARAMS='"tpow2/params.h"' -o verify verify.cpp
    $ ./sign hd 300 v.txt side.txt && ./verify v.txt && ./sign pub side.txt > pub.txt
    300 vectors, 300 valid, 0 mismatches
    $ RG_SET=tpow2 python3 ckd.py side.txt v.txt pub.txt
    account key from the master seed is the one in side: True
    300 paths, 30 at depth 31, 30 with a hardened step: 300 keys match vectors, 270 match pub, 270 extended keys match pub, 300 signatures verify, 300 secrets fit their key and sign, 300 refuse a hardened index and a child past the cap

the 270 are the paths with no hardened step. the fifth count is `ckd.py` deriving the secret a step at a time from the private side, checking t − A·s is short and signing a second message with it that verifies under the key from the public side. with the bounds lowered to 4194400 and 5243000 in both programs, which rejects about three tweaks in four, 30 of 30 keys still match, and `ckd.py` at the real bounds then matches 2 of those 30. `tpow2/hd-vectors.txt` and `tpow2/hd-side.txt` are 12 vectors from `RG_SEED=ckd ./sign hd 12`, the fifth with a hardened step and the tenth at depth 31.

## what this does not do

- the extended public key of a node with the secret of one of its descendants gives the node's secret, as in bip32, and so the secret of every other descendant.
- the derivation hash is a random oracle sampled lazily in `runC`. the step from a function oracle to lazy sampling is `lazy_count` in `Lazy.lean` for a hash-only algorithm and is not carried through this game. SHAKE256 serving as both it and the signer's hash is not modelled. the inputs of the uses differ in length or in the last byte.
- `hd_kdf_walk` in `KdfWalk.lean` joins `hd_kdf` and `walk_count`: the chance that the adversary forges or the run does not end with `InvC` is at most the bound of `hd_kdf` plus (2n + 1)·mk·n/|S|. mk, the number of seeds that give one node key under one parent, is a hypothesis: it is |S|/2^256 if the chain code is uniform given the tweak. `hmk_cc` in `Seed.lean` reduces it to the most seeds that share a part of the seed which the node key gives.
- `runC` issues a handle for a query at a key no node has, the account with the answer added, and the adversary may sign and forge under it. the code has no such key.
- the game's signer has no norm check. `hd_all_retry` is `hd_all_seed` for a signer that checks and retries, with ns times the fraction of first draws whose signature fails added. that fraction is a hypothesis for every key and handle, and `tailbound.md` gives it for a key within measured thresholds and is not in lean.
- μ, the weight of the masks that give one rounded commitment, is a hypothesis of `hd_all` and is bounded in `hd_all_mu`: for a mask in pairs it is at most ((2P)²/(2πw) + 4·exp(−H²/2w)/π) to the number of pairs of the second part, which is under 12^-640 on tpow2.
- m, the number of seeds whose tweak gives one key under one parent, is a hypothesis of `hd_all` and is bounded in `hd_all_seed` for a seed that is the sampler's inputs: at most cS·|Ω|^P·ρ^640 with ρ ≤ 1/128 on tpow2, where cS is the most seeds on one tuple of inputs. the chance that a tweak is within the bounds, which is |S|/(cS·|Ω|^P), is not bounded in lean, and SHAKE256's output serving as the inputs is the random oracle assumption. the code draws the inputs from SHAKE256(ρ ‖ 0x01) for a 32-byte ρ, so two tweaks agree with chance at least 2^-256 there, and that step is not modelled.
- the forgery's message must not have been signed under its own handle. a signature on it under another node does not stop the win.
- A is fixed before the hardened hash in `hd_all`. a hardened child keeps seedA. a master draws seedA with kseed and cc from one output, and `hardPrA_le` in `SeedA.lean` says that with seedA a uniform part drawn beside the secret the chance is at most the mean over seedA of the bound at its matrix. that the 80 bytes are uniform is the hash as a random oracle on the master seed and is not in lean.
- the cap of 2^20 signatures counts every signature under one seed node, across its descendants.
- four values in the code are 32 bytes where the statement has the long value they expand to: ρ between the derivation hash and a tweak's sampler inputs, the signer's `rnd` from which all 1152 mask pairs of a signature are drawn, kseed from which (s, e) is drawn, and the challenge hash from which the polynomial is drawn. the code also keys the challenge hash by tr, the first 32 bytes of SHAKE256(seedA ‖ t), where `G` takes the full key, so two keys with one tr share an oracle in the code. each is one more use of SHAKE256 as a random oracle and a collision term of about (uses)²/2^257. none of the five is in lean.
- that children cannot be linked without the chain code is not claimed.
- `hd_kdf_hard` in `KdfHard.lean` joins `hard_seed` and `hd_kdf` for an account that is a hardened child of a seed node. the account's material is the hardened hash at the points `xs κ` of a uniform secret κ, and the adversary `AdvH` is `AdvC` that also asks that hash, at most qH times and at any point of the game. `runT` is the game of `runC` as a tree over the hardened hash and `runT_trF` says the tree run with a table Gh is `runC` against `rsv Gh a`, the adversary with its hardened queries answered by Gh. the chance of a forgery is at most the bound of `hd_kdf` for `rsv Gh0 a`, for one fixed table Gh0, plus qH/|K|. the bounds n, qh and ns on the adversary are asked of `rsv Gh a` for every Gh. a chain of hardened steps is this once a level, by hand.
- `hd_all` in `Joint.lean` is one inequality for the game by node key with a hardened account, the sampler on the grid and its redraw loop: forgery or a run that does not end with `InvC` has chance at most the bound of `hd_kdf` under the ideal weights for the adversary with a fixed table, plus ns·P·(1/4)^R, qH/|K| and (2n + 1)·mk·n/|S|.
- for the hardened child of a node that is not a seed node the points hold s. `hard_many` applies with the term for a run that asks a point holding s, which is finding the secret key and is not bounded here.
- the ideal game's values are uniform hash outputs. that a key made from one is distributed as a fresh account key is the sampler's bound in `ctgauss`, not in lean.
- the sampler is `ctgauss` and not an exact rounded gaussian, see `sampler-distance.md`, so 2^-148 is for the exact one. `signer_grid` in `PairBound.lean` gives 2^-74 on every event over 2^20 signatures, for a sampler taken as a function from grid points to cells whose outputs lie within the rounding band δ of the exact map. that the fixed-point code is such a function is `ctgauss_props` in `CtProps.lean` from what the lean of ctgauss concludes of an output, taken as a hypothesis. `hd_ckd_grid` in `CkdGrid.lean` is `hd_ckd` for that sampler, with the MSIS and Hint-MLWE terms stated for masks drawn from the ideal weights, `sharp` of the MSIS chance and of the chance of one commitment, and 2·2^-74 added to the Hint-MLWE difference. `hd_ckd_loop` in `CkdLoop.lean` draws each pair by a loop of R uniform attempts on the box and adds ns·P·(1/4)^R.
