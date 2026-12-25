# distance of the polar sampler from a rounded gaussian

bounds the order 2 rényi divergence of one output pair of ctgauss from two independent rounded gaussians by 1 + 2^35·σ²·h², for inputs of b = 128 bits with h = 2^-(b-1) = 2^-127 and 64 ≤ σ ≤ 2^48, by counting grid points against areas cell by cell. the bound for one pair is written out by hand and not machine-checked. `Chi.lean` checks the last step of the section on the total, from one pair to every event over 2^20 signatures, and the inequality that follows the three facts. a second pass rederived each step and recomputed every constant and the total by script, and its corrections to wording and to intermediate constants are in the text. none moves the bound. no person other than the author has read it. it uses that the 128-bit code returns the correct rounding outside a band of less than 2^-127 around the half-integers, which ctgauss's proofs give.

## setting

σ'² = σ² − 1/12. the grid G is the points (a0·h, a1·h) with a in [−2^(b−1), 2^(b−1))², D is 0 < |x|² < 1, and the sampler draws x uniform on G ∩ D and returns round(y(x)) with y(x) = x·sqrt(2σ'²·(−ln s)/s), s = |x|². for x uniform on D, y(x) is exactly N(0, σ'²·I), so with ψ(y) = (y/R)·ρ(R), ρ(R) = exp(−R²/(4σ'²)), R = |y|, the inverse of y, and E_c = ψ(c + [−1/2, 1/2)²) for c in Z², the ideal probability of c is Q_c = A_c/π with A_c the area of E_c. the sampler's is P_c = n_c/n_D with n_c the number of grid points sent to c and n_D = |G ∩ D|. the divergence minus 1 is Σ_c (P_c − Q_c)²/Q_c.

Dψ has singular values λ_r = R·ρ/(2σ'²) along the radius and λ_t = ρ/R across it, and determinant ρ²/(2σ'²).

## three facts

(1) a curve of length ℓ meets at most 4(ℓ/h + 1) of the squares g + [0, h)², g in G, since a piece of length h has diameter at most h and meets at most 4.

(2) a square that does not meet the boundary of E_c lies inside or outside it, so |m_c·h² − A_c| ≤ h²·b_c, with m_c the number of grid points in E_c and b_c the number of squares that meet the boundary.

(3) ctgauss returns the correct rounding unless a coordinate of y is within δ < 2^-127 of a half-integer, and then possibly the neighbouring integer. such a point is within 2√2·δ < 2h of the boundary of E_c in x, the √2 for a point near a corner with both coordinates off, since λ_r, λ_t ≤ 2 where there is a half-integer line, so each of its coordinates is within 2h of a boundary point's and that boundary point lies in one of 16 squares around it. a square counted in b_c therefore accounts for at most 16 such points and |n_c − m_c| ≤ 16·b_c. with (2), |n_c·h² − A_c| ≤ 17·h²·b_c. ctgauss's lean proof gives δ = 2^-128 + 2^-148 for the 128-bit code, from integer facts cbmc checks on it.

the same count on the unit circle, with the origin left out of D, gives n_D·h² = π(1 + ε) with |ε| ≤ 9h, and

    (P_c − Q_c)²/Q_c ≤ 2/(π(1 − |ε|)²) · ((n_c·h² − A_c)²/A_c + ε²·A_c).

the last term sums to at most 81π·h².

## the cells

no grid point has R above R_h = σ'·sqrt(4·127·ln 2) = 18.77σ'. on one cell R varies by at most √2, so on a cell that reaches below 18.8σ' ρ varies by a factor of at most exp((2√2·18.8σ' + 2)/(4σ'²)) ≤ 1.232.

bulk cells: c ≠ 0 with ρ ≥ 8σ'h on the whole cell. then A_c ≥ 32h², and the isoperimetric inequality gives the boundary length L_c ≥ 2·sqrt(π·A_c) ≥ 20h, so b_c ≤ 4.2·L_c/h and (n_c·h² − A_c)² ≤ 5098·h²·L_c². L_c ≤ 4·max(λ_r, λ_t) over the cell and A_c ≥ min ρ²/(2σ'²), which with |c| − √2/2 ≤ R ≤ |c| + √2/2 give

    L_c²/A_c ≤ 35.5·|c|²/σ'² + 577·σ'²/|c|².

summed over 0 < |c| ≤ 18.9σ' the first term is at most 7.14·10^6·σ'², by the integral out to 18.9σ' + √2/2, and the second at most 1.33·10^5·σ'² for σ ≤ 2^48, which is 7.3·10^6·σ'² together, so the bulk cells give Σ (n_c·h² − A_c)²/A_c ≤ 3.8·10^10·σ²·h².

the cell c = 0: its boundary is the unit circle and the image of the square's boundary, of length at most 14.3 in two pieces, and A_0 ≥ π(1 − exp(−1/(8σ'²))) ≥ 0.39/σ². it gives at most (17·4.2·14.3)²/0.39 ≤ 2.7·10^6·σ²·h², and 3.2·10^6 is used below.

small cells: the rest, whose preimages lie in |x| ≤ 9.9σ'h. (P − Q)²/Q ≤ P²/Q + Q. the Q sum to at most (9.9σ'h)² = 98·σ'²·h². a small cell that no grid point is sent to contributes only its Q. one that a grid point g is sent to has g within 2h of it and A_c ≥ |g|²/(5.1σ'²) and n_c·h² ≤ A_c + 68·L_c·h + 68h², so P_c²/Q_c ≤ (3/(π(1 − |ε|)²))(A_c + 4624·h²·L_c²/A_c + 4624·h⁴/A_c), and the factor (1 − |ε|)^-2 is below 1 + 2^-120 and inside the rounding of the constants that follow. the first sums to 3·98·σ'²·h². the second is (2/π)·6936·h²·L_c²/A_c, and since no cell is both bulk and small it is covered by taking 7000 in place of 5098 against the sum of L_c²/A_c above. the third is at most (13872/π)·5.1·σ'²·h²·Σ 1/|m|² over 0 < |m| ≤ 9.9σ' in Z², which is at most 5.1·10^6·σ²·h².

## total

    Σ_c (P_c − Q_c)²/Q_c ≤ (2/π)·1.01·(7000·7.3·10^6 + 3.2·10^6 + 81π)·σ²·h² + 5.2·10^6·σ²·h² < 3.3·10^10·σ²·h² < 2^35·σ²·h².

at σ² = 2^41 this is 2^-178 a pair and at σ² = 2^12 it is 2^-207. a signature draws 1152 pairs at σ² = 2^41, each from its own 32 bytes of the stream and so independent, and a rejected attempt draws a new pair with the same law, so over 2^20 signatures the χ² distance of everything the signer samples from the ideal is at most 2^-147.8 and the statistical distance at most half its square root, 2^-74.9.

`polar_dist.py` measures 2^4·σ²·h² at b from 12 to 15, against 2^35 here. the gap is that (1) charges every boundary square a full h² with one sign.

with inputs of 64 bits, h = 2^-63, R_h = 13.22σ' and δ = 2^-128 + 2^-149 is far below h, so 4 squares stand in place of 16 and the constant is 2^30. that is 2^-55 a pair at σ² = 2^41 and only 2^-13.4 in statistical distance over 2^20 signatures, which is why `ctgauss/` here is the 128-bit branch.
