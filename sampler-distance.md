# distance of the polar sampler from a rounded gaussian

bounds the order 2 rényi divergence of one output pair of ctgauss from two independent rounded gaussians by 1 + 2^35·σ²·h², for inputs of b = 128 bits with h = 2^-(b-1) = 2^-127 and 64 ≤ σ ≤ 2^48, by counting grid points against areas cell by cell. the argument uses no curve lengths and no isoperimetric inequality, and every step of it is checked in lean: `pair_bound` in `PairBound.lean` is the statement and each section below names the theorems it rests on. `sampler_consts.py` evaluates the bound that lean proves and gives 2^33.35 at σ = 2^48. what lean takes as given is that the 128-bit code returns the correct rounding outside a band of δ = 2^-128 + 2^-148 < h around the half-integers, which ctgauss's proofs give.

## setting

σ'² = σ² − 1/12. the grid G is the points (a0·h, a1·h) with a in [−2^(b−1), 2^(b−1))², D is 0 < |x|² < 1, and the sampler draws x uniform on G ∩ D and returns out(x) in Z². y(x) = x·sqrt(2σ'²·(−ln s)/s) with s = |x|², and ψ(y) = y·φ(|y|²) with φ(t) = exp(−t/(4σ'²))/√t, so that ψ(y(x)) = x on D (`psi_ymap` in `Polar.lean`). ρ(R) = exp(−R²/(4σ'²)) = R·φ(R²) is |ψ(y)| at |y| = R, and |x|² = ρ(|y(x)|)² (`nsq_of_ymap`).

for c in Z² the cell is c + [−1/2, 1/2)², cell⁺ is c + [−1/2 − δ, 1/2 + δ]² and cell⁻ is c + [−1/2 + δ, 1/2 − δ]². A_c is the area of the preimage of the cell under y in D. the ideal probability of c is Q_c = A_c/π, and the sampler's is P_c = n_c/n_D with n_c the number of grid points sent to c and n_D = |G ∩ D|. the two hypotheses on the sampler are y(x) in cell⁻ ⇒ out(x) = c and y(x) in cell⁺ of out(x), so n_c lies between the numbers of grid points with y in cell⁻ and in cell⁺ (`ncnt_between` in `Samp.lean`, `zero_between` in `Outs.lean` for c = 0).

a_c and b_c are the least and greatest |y| on cell⁺: a_c² = Σ max(|c_i| − 1/2 − δ, 0)² and b_c² = Σ (|c_i| + 1/2 + δ)² (`radii_true` in `Radii.lean`). T is the box |c|_∞ ≤ M with M = ⌈19σ'⌉ + 1. a grid point has |x| ≥ h, so |y(x)|² ≤ 4σ'²·127·ln 2 ≤ (19σ')², and every output is in T (`out_in_box`), so Σ_T P = 1 (`ncnt_sum`, `pair_facts` in `Join.lean`). then (`chi_split` in `Pair.lean`)

    Σ_T P²/Q ≤ 1 + Σ_T (P − Q)²/Q + r,  r = 1 − Σ_T Q.

## five facts

(1) a set whose coordinates each vary by at most h meets at most 4 of the squares g + [0, h)² (`few_squares` in `Grid.lean`).

(2) for a measurable E the number m of grid points in E has |m·h² − area(E)| ≤ h²·b, with b the number of squares that hold a point of E and a point outside (`count_area`), and each of those holds a point of the frontier of E (`mixed_frontier`, a square being convex).

(3) y is continuous away from 0, so the frontier of y⁻¹(S) lies in y⁻¹ of the frontier of S and the point 0. by ψ(y(x)) = x the first is the image under ψ of the frontier of S (`frontier_pre` in `Area.lean`, for S with 0 not on its frontier, y being 0 outside the disc).

(4) between two points with a ≤ |y| ≤ b each coordinate of ψ moves by at most Λ(a, b) = φ(a²)·(1 + b²/(2σ'²) + b²/a²) times their distance (`psi_lip` in `Polar.lean`), from |φ'| ≤ φ(a²)·(1/(4σ'²) + 1/(2a²)) and ||y|² − |y'|²| ≤ 2b·|y − y'|.

(5) the area of y⁻¹(S) is the integral over S of ρ²/(2σ'²), by the change of variables ψ whose jacobian has determinant −ρ²/(2σ'²) (`area_pre`, and `area_bounds` for the two bounds used below).

## one cell

take c ≠ 0 and Λ_c = Λ(a_c, b_c). the frontier of cell⁺ is four segments of length 1 + 2δ. cut each into ⌈(1 + 2δ)·Λ_c/h⌉ pieces. by (4) the image of a piece varies by at most h in each coordinate, so by (1), (3) and (2), with one more square for the point 0, and the same for cell⁻ (`cell_gap` in `Gap.lean`, on `rect_count` and `sandwich` in `Cell.lean`),

    |n_c·h² − A_c| ≤ 16·(1 + 2δ)·Λ_c·h + 17·h² + 8δ·ρ(a_c)²/(2σ'²).

by (5) ρ(b_c)²/(2σ'²) ≤ A_c ≤ (1 + 2δ)²·ρ(a_c)²/(2σ'²) (`cell_area`). with V ≥ ρ(a_c)²/ρ(b_c)² = exp((b_c² − a_c²)/(2σ'²)) and G_c = (1 + b_c²/(2σ'²) + b_c²/a_c²)²/a_c² (`lam_sq_over_A` in `Term2.lean`),

    Λ_c²/A_c ≤ 2σ'²·V·G_c.

b_c² − a_c² ≤ 8(1/2 + δ)·|c|_∞ + 2(1/2 + δ)² (`bb_sub_aa`), and on T that is at most 0.69·2σ'², so V = 2 (`V_le_two` in `Num.lean`).

the same count on the unit circle gives n_D·h² = π(1 + ε) with |ε| ≤ 11h (`disc_count` in `Disc.lean`, `eps_exists` in `PairBound.lean`). the circle is covered by 4⌈2/h⌉ pieces, each the graph over one coordinate of a function of slope at most 1 on a slab of width at most h, so no angles are used. then (`cell_alg` in `Chi.lean`)

    (P_c − Q_c)²/Q_c ≤ 2/(π(1 − |ε|)²) · ((n_c·h² − A_c)²/A_c + ε²·A_c).

a cell that some grid point is sent to cell⁺ of. the square of the three terms is split as (1 + η)·(16(1 + 2δ)·Λ_c·h)² + 2(1 + 1/η)·((17h²)² + (8δ·ρ(a_c)²/(2σ'²))²) with η = 1/10 (`hit_term` in `Term.lean`, `cell_term_hit`). the last is at most (8δ·V·A_c)².

a cell with no grid point in cell⁺. n_c = 0 and the term is A_c/π, with A_c·(1 − 8δ·V) ≤ 16(1 + 2δ)·Λ_c·h + 17h². if 16(1 + 2δ)·Λ_c ≥ 170h then A_c ≤ (13/10)·(16(1 + 2δ)·Λ_c·h)²/A_c. otherwise φ(a_c²) ≤ Λ_c < (170/16)·h and A_c ≤ (1 + 2δ)²·φ(a_c²)²·a_c²/(2σ'²) ≤ 57·h²·a_c²/σ'² (`cell_term_unhit`).

`cell_term` in `Cellt.lean` is the two cases as one bound:

    (P_c − Q_c)²/Q_c ≤ 2/(π(1 − |ε|)²) · ((1 + η)·(16(1 + 2δ)h)²·2σ'²·V·G_c + 2(1 + 1/η)·(B_c + 64δ²V²·A_c) + ε²·A_c) + 57·h²·a_c²/(π·σ'²),

with B_c = (17h²)²/A_c if a grid point is sent to cell⁺ and 0 if not.

## the sum

over the cells c ≠ 0 of T (`sum_terms` in `Sumt.lean`).

G_c. for δ ≤ 1/1000, b_c² ≤ 18.11·a_c² and |c|² ≤ 8.04·a_c² (`cell_facts` in `Sums.lean`), and b_c² ≤ 2(M + 1/2 + δ)², so G_c ≤ 19.11²·8.04/|c|² + 19.11·18.11/σ'² + 18.11·(M + 1/2 + δ)²/(2σ'⁴). the sum of 1/|c|² over 0 < |c|_∞ ≤ M is at most 4H_M + 2H_M² with H_M = 1 + 1/2 + ... + 1/M ≤ 1 + ln M (`lat_sum` in `Lat.lean`), and there are at most (2M + 1)² cells (`sum_G`).

B_c. a grid point g = h·k with y(g) in cell⁺ has |g|² = ρ(|y(g)|)² ≤ ρ(a_c)² ≤ 2σ'²·V·A_c, so (17h²)²/A_c ≤ 578·σ'²·V·h²/|k|² (`hit_point` in `HitSum.lean`). a point lies in at most 4 of the cell⁺ (`mult4`), so Σ B_c ≤ 4·578·σ'²·V·h²·(4H_N + 2H_N²) with N = 1/h (`hit_sum`).

A_c. the preimages of distinct cells are disjoint in D, so Σ A_c ≤ π (`area_sum`).

a_c². at most (2M + 1)² cells with a_c² ≤ 2(M + 1/2 + δ)².

the cell 0. its frontier in D is the unit circle and the image of the frontier of a square, on which 1/2 − δ ≤ |y| ≤ 1 + 2δ and Λ·(1 + 2δ) ≤ 11, so with 11/h pieces a side and 4/h on the circle |n_0·h² − A_0| ≤ 208h + h² + 8δ/(2σ'²) (`zero_count` in `Disc.lean`, `zero_dev` in `Zero.lean`, `zero_pieces`). A_0 ≥ exp(−1/(8σ'²))/(16σ'²) from a rectangle of area 1/8 inside the cell (`zero_area` in `Pair.lean`), which gives the term of the cell 0 (`zero_term`).

r. a point outside the cells of T has |y| ≥ M + 1/2 (`out_box` in `Join.lean`), so ρ(|y|)² ≤ exp(−361/2) ≤ 2^-254 = h² (`tail_small`), and the part of D not in a preimage lies in a square of half side h and the point 0, so π·r ≤ 4h² (`rest_small` in `Rest.lean`).

`pair_join` in `Join.lean` is the sum of these for any h, σ', δ, M, V, η that meet the conditions above.

## total

with H_M ≤ 38 for M ≤ 2^53, H_N ≤ 90 for N = 2^127 (`Hn_M`, `Hn_N`), 4095 ≤ σ'², M² ≤ 400·σ'² and 2/(π(1 − |ε|)²) ≤ 0.65, `big_num` in `Big.lean` bounds the parts in units of σ'²·h² by

    0.65·(1.76·10^10 + 1.7·10^9 + 1) + 0.65·(1.5·10^6 + 1) + 2.5·10^7 + 1 = 1.26·10^10 = 2^33.55 < 2^35,

the first bracket being the G_c part, the B_c part and ε², the second the cell 0 and ε², then the a_c² part and r. `sampler_consts.py` evaluates the same expression without the rounding up and gives 2^32.27 at σ = 64 and 2^33.35 at σ = 2^48. so (`pair_bound`, with σ'² ≤ σ²)

    Σ_T P²/Q ≤ 1 + 2^35·σ'²·h².

at σ² = 2^41 the bound is 2^-178 a pair and at σ² = 2^12 it is 2^-207. a signature draws 1152 pairs at σ² = 2^41, each from its own 32 bytes of the stream and so independent, and a rejected attempt draws a new pair with the same law, so over 2^20 signatures the χ² distance of everything the signer samples from the ideal is at most 2^-147.8 and the statistical distance at most half its square root, 2^-74.9. `signer_grid` in `PairBound.lean` is this step with 2^-74, for σ'² ≤ 2^41 and any event over at most 1152·2^20 pairs.

`polar_dist.py` measures 2^4·σ²·h² at b from 12 to 15, against 2^33 here. the gap is that (1) and (2) charge every square on a frontier a full h² with one sign, that b_c/a_c is bounded by its value next to the cell 0, and that the 1/|c|² sum is taken as a product of two harmonic sums.

with inputs of 64 bits, h = 2^-63 and M = ⌈13.3σ'⌉ + 1, `sampler_consts.py 64` evaluates the same expression to 2^31.36 at σ² = 2^41 and 2^32.76 at σ = 2^48. at σ² = 2^41 that is at most 2^32·σ²·h², 2^-53 a pair, and only 2^-12.4 in statistical distance over 2^20 signatures, which is why `ctgauss/` here is the 128-bit branch. lean has the 128-bit case only.

## what is not in lean

the sampler is taken as a function out from grid points to Z² with the two properties in the setting. that the fixed-point code is such a function with δ = 2^-128 + 2^-148 is the error analysis of the code: `ctgauss_props` in `CtProps.lean` derives the two properties from the conclusions of `ctgauss_pair_correct` and `ctgauss_pair_near` there, taken as a hypothesis. the pairs are independent by hypothesis, which is the product in the statement of `signer_grid`. `hd_ckd_grid` in `CkdGrid.lean` joins the bound to `hd_ckd`, with a coin of the game P uniform grid points. `hd_ckd_loop` in `CkdLoop.lean` makes a coin P loops of R uniform attempts on the box, a loop giving the first attempt in the punctured disc, and adds ns·P·(1/4)^R for the coins on which some loop rejects all R. the code's loop has no cap on the attempts.
