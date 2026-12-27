# distance of the polar sampler from a rounded gaussian

bounds the order 2 rényi divergence of one output pair of ctgauss from two independent rounded gaussians by 1 + 2^35·σ²·h², for inputs of b = 128 bits with h = 2^-(b-1) = 2^-127 and 64 ≤ σ ≤ 2^48, by counting grid points against areas cell by cell. `sampler_consts.py` computes every constant below and gives 2^33.05 for the total. the argument is written for lean: it uses no curve lengths and no isoperimetric inequality. the steps marked with a file name are checked there, and the rest are by hand and read by no person other than the author. it uses that the 128-bit code returns the correct rounding outside a band of δ = 2^-128 + 2^-148 < h around the half-integers, which ctgauss's proofs give.

## setting

σ'² = σ² − 1/12. the grid G is the points (a0·h, a1·h) with a in [−2^(b−1), 2^(b−1))², D is 0 < |x|² < 1, and the sampler draws x uniform on G ∩ D and returns out(x) in Z². y(x) = x·sqrt(2σ'²·(−ln s)/s) with s = |x|², and ψ(y) = y·φ(|y|²) with φ(t) = exp(−t/(4σ'²))/√t, so that ψ(y(x)) = x on D (`psi_ymap` in `Polar.lean`). ρ(R) = exp(−R²/(4σ'²)) = R·φ(R²) is |ψ(y)| at |y| = R.

for c in Z² the cell is c + [−1/2, 1/2)², cell⁺ is c + [−1/2 − δ, 1/2 + δ]² and cell⁻ is c + [−1/2 + δ, 1/2 − δ]². E_c, E_c⁺ and E_c⁻ are their preimages under y in D, with areas A_c, A_c⁺ and A_c⁻. the ideal probability of c is Q_c = A_c/π, and the sampler's is P_c = n_c/n_D with n_c the number of grid points sent to c and n_D = |G ∩ D|. ctgauss gives y(x) in cell⁻ ⇒ out(x) = c ⇒ y(x) in cell⁺, so n_c lies between the numbers of grid points in E_c⁻ and E_c⁺.

a_c and b_c are the least and greatest |y| on cell⁺. a cell c ≠ 0 is near if a_c ≤ R1 = 18.8σ'. T is the cell 0 and the near cells. a grid point has |x| ≥ h, so |y(x)| ≤ R_h = σ'·sqrt(4·127·ln 2) = 18.77σ', and every cell some grid point is sent to is in T. with S = Σ_T P²/Q, S − 1 = Σ_T (P − Q)²/Q + r and r = 1 − Σ_T Q.

## five facts

(1) a set whose coordinates each vary by at most h meets at most 4 of the squares g + [0, h)² (`few_squares` in `Grid.lean`).

(2) for a measurable E the number m of grid points in E has |m·h² − area(E)| ≤ h²·b, with b the number of squares that hold a point of E and a point outside (`count_area`), and each of those holds a point of the frontier of E (`mixed_frontier`, a square being convex).

(3) y is continuous away from 0, so the frontier of y⁻¹(S) lies in y⁻¹ of the frontier of S and the point 0. by ψ(y(x)) = x the first is the image under ψ of the frontier of S (`frontier_pre` in `Area.lean`, for S with 0 not on its frontier, y being 0 outside the disc).

(4) between two points with a ≤ |y| ≤ b each coordinate of ψ moves by at most Λ(a, b) = φ(a²)·(1 + b²/(2σ'²) + b²/a²) times their distance (`psi_lip` in `Polar.lean`), from |φ'| ≤ φ(a²)·(1/(4σ'²) + 1/(2a²)) and ||y|² − |y'|²| ≤ 2b·|y − y'|.

(5) the area of y⁻¹(S) is the integral over S of ρ²/(2σ'²), by the change of variables ψ whose jacobian has determinant −ρ²/(2σ'²) (`area_pre`, and `area_bounds` for the two bounds used below).

## one cell

take c ≠ 0 and Λ_c = Λ(a_c, b_c). the frontier of cell⁺ is four segments of length 1 + 2δ. cut each into ⌈(1 + 2δ)·Λ_c/h⌉ pieces. by (4) the image of a piece varies by at most h in each coordinate, so by (1), (3) and (2), with one more square for the point 0, and the same for cell⁻,

    |n_c·h² − A_c| ≤ 16·(1 + 2δ)·Λ_c·h + 17·h² + (A_c⁺ − A_c⁻).

`rect_count` in `Cell.lean` is the count for one closed rectangle with each side in n pieces, h²·(16n + 1), and `sandwich` joins the two rectangles. `cell_dev` in `Samp.lean` is the display above with n pieces a side in place of the ceiling, and `ncnt_between` is the statement that n_c lies between the two counts.

by (5) A_c ≥ ρ(b_c)²/(2σ'²) and A_c⁺ − A_c⁻ ≤ 8δ·ρ(a_c)²/(2σ'²) ≤ 8δ·v²·A_c (`frame_area` for the first), where v = ρ(a_c)/ρ(b_c) = exp((b_c² − a_c²)/(4σ'²)) ≤ 1.231 for a near cell, since b_c − a_c ≤ √2·(1 + 2δ). so

    Λ_c²/A_c ≤ 2σ'²·v²·(1 + b_c²/a_c² + b_c²/(2σ'²))²/a_c².

## the sum

the same count on the unit circle gives n_D·h² = π(1 + ε) with |ε| ≤ 10.2h (`disc_count` in `Disc.lean`). the circle is covered by 4⌈2/h⌉ pieces, each the graph over one coordinate of a function of slope at most 1 on a slab of width at most h, so no angles are used. then (`cell_alg` in `Chi.lean`)

    (P_c − Q_c)²/Q_c ≤ 2/(π(1 − |ε|)²) · ((n_c·h² − A_c)²/A_c + ε²·A_c).

near cells that a grid point g is sent to. (n_c·h² − A_c)² ≤ 3·((16(1 + 2δ)·Λ_c·h)² + (17h²)² + (8δ·v²·A_c)²). for the middle term |g| = ρ(|y(g)|) ≥ ρ(b_c), so h⁴/A_c ≤ 2σ'²·v²·h²/|m|² with m = g/h in Z², and distinct cells have distinct m. the sum of 1/|m|² over 0 < |m|_∞ ≤ 2^127 is at most 8·(1 + 127·ln 2), by 8k points with |m|_∞ = k.

near cells that no grid point is sent to. (P − Q)²/Q = Q = A_c/π, and A_c·(1 − 8δ·v²) ≤ 16(1 + 2δ)·Λ_c·h + 17h². if 16(1 + 2δ)·Λ_c ≥ 17h then A_c ≤ (32(1 + 2δ)·Λ_c·h)²/A_c up to the factor on the left. otherwise ρ(a_c)/a_c ≤ Λ_c < (17/16)·h, so E_c is inside the disc of radius (17/16)·R1·h, and these cells have Q summing to at most ((17/16)·18.8)²·σ'²·h² = 399·σ'²·h².

both kinds have Λ_c²·h²/A_c with a factor of at most (2/π)·3·16² = 489. for the sum, a cell with |c|_∞ = k has a_c ≥ k − 1/2 − δ ≥ 0.4999k and b_c ≤ √2·(k + 1/2 + δ) ≤ 2.1215k, there are 8k of them, and k ≤ R1 + 1. expanding the square,

    Σ Λ_c²/A_c ≤ (1.30·10^6 + 1.47·10^6 + 1.54·10^7)·σ² = 1.83·10^7·σ²,

the first from the sum of 1/k up to 18.8·2^48 + 1, the second from the number of cells and the third from the sum of k³.

the cell 0. its frontier in D is the unit circle and the image of the frontier of the square, on which 1/2 − δ ≤ |y| ≤ (1/2 + δ)·√2 and Λ ≤ 6.01, so it meets at most 129.1/h squares (`zero_count`). A_0 ≥ 0.49/σ² by (5), which gives at most 2.17·10^4·σ²·h².

r. a cell that is neither 0 nor near has |y| > R1 on it, so its preimage is inside the disc of radius ρ(R1), and r ≤ ρ(R1)² = 0.52·h².

## total

    S − 1 ≤ (489·1.83·10^7 + 1.2·10^6 + 399 + 2.17·10^4 + 1)·σ²·h² = 8.92·10^9·σ²·h² = 2^33.05·σ²·h² < 2^35·σ²·h².

at σ² = 2^41 the bound 2^35·σ²·h² is 2^-178 a pair and at σ² = 2^12 it is 2^-207. a signature draws 1152 pairs at σ² = 2^41, each from its own 32 bytes of the stream and so independent, and a rejected attempt draws a new pair with the same law, so over 2^20 signatures the χ² distance of everything the signer samples from the ideal is at most 2^-147.8 and the statistical distance at most half its square root, 2^-74.9. `signer_distance` in `Chi.lean` checks this last step with 2^-74.

`polar_dist.py` measures 2^4·σ²·h² at b from 12 to 15, against 2^33 here. the gap is that (1) and (2) charge every square on a frontier a full h² with one sign, and that the sum over cells bounds b_c/a_c by its value at k = 1.

with inputs of 64 bits, h = 2^-63, R_h = 13.22σ' and R1 = 13.3σ', `sampler_consts.py 64` gives 2^31.25 and so at most 2^32·σ²·h². that is 2^-53 a pair at σ² = 2^41 and only 2^-12.4 in statistical distance over 2^20 signatures, which is why `ctgauss/` here is the 128-bit branch.

## what is in lean

the five facts, ψ(y(x)) = x, the inequality for one term and the step from one pair to the signer. the count for one cell, the area of the frame, the count for the unit disc and the count for the cell 0. also two pieces of the sum in a looser form than above: `lat_sum` in `Lat.lean` bounds the sum of 1/|m|² over the nonzero points with |m|_∞ ≤ M by 4H + 2H² with H = 1 + 1/2 + ... + 1/M ≤ 1 + ln M, where the text above has 8H, and `rest_small` in `Rest.lean` bounds r by 4ρ² where every point outside the cells of T has ρ(|y|) ≤ ρ, the disc being put inside a square. also the pieces of one term: `cell_gap` and `cell_area` in `Gap.lean` are the display for |n_c·h² − A_c| and the two bounds on A_c in closed form, `radii_true` and `bb_sub_aa` in `Radii.lean` give a_c, b_c and b_c² − a_c² ≤ 8(1/2 + δ)·|c|_∞ + 2(1/2 + δ)², and `hit_term` in `Term.lean` is the inequality for one term with (α + β + γ)² split as (1 + η)·α² + 2(1 + 1/η)·(β² + γ²) in place of the factor 3. `cell_term_hit` and `cell_term_unhit` in `Term2.lean` are the term of one cell in closed form, for a cell that a grid point is sent to and for one that none is: the second takes the two cases at 16(1 + 2δ)·Λ_c ≥ 170h in place of 17h, which gives 13/10 on the Λ part and 57·h²·a_c²/σ'² in place of the disc. `sum_G` in `Sums.lean` sums the lipschitz part over the cells c ≠ 0 of a box of half side M: with q = 18.11 it is at most (1 + q)²·8.04·(4H_M + 2H_M²) + (2M + 1)²·((1 + q)·q/σ'² + q·(M + 1/2 + δ)²/(2σ'⁴)), where 18.11 bounds b_c²/a_c² and 8.04 bounds |c|²/a_c² for δ ≤ 1/1000. `zero_dev` in `Zero.lean` is the count for the cell 0 with its rounding band. `cell_term` in `Cellt.lean` is the term of one cell c ≠ 0 from the grid itself: it takes a count between the counts of the preimages of the narrowed and the widened cell and joins the pieces above, with (17h²)²/A_c counted only when a grid point is sent to the widened cell. `hit_sum` in `HitSum.lean` sums that part: a grid point k sent to the widened cell gives (17h²)²/A_c ≤ 578·σ'²·V·h²/|k|², a point lies in at most 4 widened cells, so the sum is at most 4·578·σ'²·V·h²·(4H_N + 2H_N²) with N = 1/h. the factor 4 is not in the text above, which takes the cells as disjoint. `sum_terms` in `Sumt.lean` sums `cell_term` over the cells c ≠ 0 of a box of half side M with `sum_G`, `hit_sum` and Σ A_c ≤ π, and bounds the 57·h²·a_c²/σ'² part by the number of cells times the greatest a_c². `Pair.lean` has Σ P²/Q ≤ 1 + Σ (P − Q)²/Q + r (`chi_split`) and the term of the cell 0 (`zero_term`), with A_0 ≥ exp(−1/(8σ'²))/(16σ'²) from a rectangle of area 1/8 inside the cell in place of the whole cell. `Num.lean` has the numbers for σ'² ≥ 4095 and a box with M² ≤ 400·σ'²: exp((b_c² − a_c²)/(2σ'²)) ≤ 2 on every cell of the box, H_N ≤ 90 for N = 2^127, H_M ≤ 38 for M ≤ 2^53 and exp(−361/2) ≤ 2^-254. `Outs.lean` has the sampler's counts: a grid point is sent to a cell of the box when 4·σ'²·ln N ≤ (M − 1)² (`out_in_box`), the counts add up to the number of grid points of the punctured disc (`ncnt_sum`), and the count of the cell 0 lies between the counts of the two squares (`zero_between`). `pair_join` in `Join.lean` joins these for the sampler's own counts: with P_c the number of grid points of the punctured disc sent to c over their number, Q_c = A_c/π and T the box, Σ_T P²/Q is at most 1 plus the bound of `sum_terms`, the term of the cell 0 and 4ρ²/π for exp(−(M + 1/2)²/(2σ'²)) ≤ ρ². its hypotheses on the sampler are the two of `ncnt_between`: a grid point whose image lies in the narrowed cell of c is sent to c, and every image lies in the widened cell of its output. `pair_facts` gives Σ P = 1, Q > 0 and Σ Q ≤ 1. `big_num` in `Big.lean` puts that bound under 2^35·σ'²·h²: with V = 2, η = 1/10, 11/h pieces a side for the cell 0 and a box of half side M = ⌈19σ'⌉ + 1 the parts are at most 1.76·10^10 (lipschitz), 1.7·10^9 ((17h²)²/A), 2.5·10^7 (cells with no grid point), 1.5·10^6 (cell 0) and 1 (each of ε², the frame and the mass outside the box) times σ'²·h², the factor 2/(π(1 − |ε|)²) is at most 0.65, and the total 1.26·10^10 is under 2^35 = 3.44·10^10. `pair_bound` in `PairBound.lean` is the statement for one pair: for h = 2^-127, 4095 ≤ σ'² ≤ 2^96 and 0 < δ ≤ h there is a box T with Σ_T P = 1, Q > 0, Σ_T Q ≤ 1 and Σ_T P²/Q ≤ 1 + 2^35·σ'²·h². `signer_grid` puts it into `signer_distance` for σ'² ≤ 2^41, so the signer's bound 2^-74 no longer has a hypothesis on Σ P²/Q.

what these theorems assume about the sampler: its output for the grid point k is a function `out k`, a grid point whose image under y lies in the narrowed cell of c has output c, and every image lies in the widened cell of its output. that the fixed-point code satisfies these two with δ = 2^-128 + 2^-148 is the error analysis of the code and is not in lean. the constants in lean are looser than the ones above (2^33.55 against 2^33.05) and the text above has not been restated to them. the text and `sampler_consts.py` will be restated with the looser sums when that theorem is checked, and a rough estimate with them, not yet computed by the script, stays near 2^33.
