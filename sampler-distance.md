# distance of the polar sampler from a rounded gaussian

bounds the order 2 rényi divergence of one output pair of ctgauss from two independent rounded gaussians by 1 + 2^30·σ²·h², for inputs of b bits with h = 2^-(b-1) = 2^-63 and 64 ≤ σ ≤ 2^48, by counting grid points against areas cell by cell. written out by hand, not machine-checked, and nobody else has read it.

## setting

σ'² = σ² − 1/12. the grid G is the points (a0·h, a1·h) with a in [−2^(b−1), 2^(b−1))², D is 0 < |x|² < 1, and the sampler draws x uniform on G ∩ D and returns round(y(x)) with y(x) = x·sqrt(2σ'²·(−ln s)/s), s = |x|². for x uniform on D, y(x) is exactly N(0, σ'²·I), so with ψ(y) = (y/R)·ρ(R), ρ(R) = exp(−R²/(4σ'²)), R = |y|, the inverse of y, and E_c = ψ(c + [−1/2, 1/2)²) for c in Z², the ideal probability of c is Q_c = A_c/π with A_c the area of E_c. the sampler's is P_c = n_c/n_D with n_c the number of grid points sent to c and n_D = |G ∩ D|. the divergence minus 1 is Σ_c (P_c − Q_c)²/Q_c.

Dψ has singular values λ_r = R·ρ/(2σ'²) along the radius and λ_t = ρ/R across it, and determinant ρ²/(2σ'²).

## three facts

(1) a curve of length ℓ meets at most 4(ℓ/h + 1) of the squares g + [0, h)², g in G, since a piece of length h has diameter at most h and meets at most 4.

(2) a square that does not meet the boundary of E_c lies inside or outside it, so |m_c·h² − A_c| ≤ h²·b_c, with m_c the number of grid points in E_c and b_c the number of squares that meet the boundary.

(3) ctgauss returns the correct rounding unless a coordinate of y is within 2^-128 + 2^-149 of a half-integer, and then possibly the neighbouring integer. such a point is within 2^-127 of the boundary of E_c in x, since λ_r, λ_t ≤ 2 where there is a half-integer line, so it is a corner of a square counted in b_c and |n_c − m_c| ≤ 4·b_c. with (2), |n_c·h² − A_c| ≤ 5·h²·b_c.

the same count on the unit circle gives n_D·h² = π(1 + ε) with |ε| ≤ 9h, and

    (P_c − Q_c)²/Q_c ≤ 2/(π(1 − |ε|)²) · ((n_c·h² − A_c)²/A_c + ε²·A_c).

the last term sums to at most 81π·h².

## the cells

no grid point has R above R_h = σ'·sqrt(4·63·ln 2) = 13.22σ'. on one cell R varies by at most √2, so ρ varies by a factor of at most exp((2√2·13.3σ' + 2)/(4σ'²)) ≤ 1.16.

bulk cells: c ≠ 0 with ρ ≥ 8σ'h on the whole cell. then A_c ≥ 32h², and the isoperimetric inequality gives the boundary length L_c ≥ 2·sqrt(π·A_c) ≥ 20h, so b_c ≤ 4.2·L_c/h and (n_c·h² − A_c)² ≤ 441·h²·L_c². L_c ≤ 4·max(λ_r, λ_t) over the cell and A_c ≥ min ρ²/(2σ'²), which with |c| − 0.71 ≤ R ≤ |c| + 0.71 give

    L_c²/A_c ≤ 31.6·|c|²/σ'² + 514·σ'²/|c|².

summed over 0 < |c| ≤ 13.4σ' the first term is at most 1.63·10^6·σ'² and the second at most 1.2·10^5·σ'² for σ ≤ 2^48, so the bulk cells give Σ (n_c·h² − A_c)²/A_c ≤ 7.7·10^8·σ²·h².

the cell c = 0: its boundary is the unit circle and the image of the square's boundary, of length at most 14.3 in two pieces, and A_0 ≥ π(1 − exp(−1/(8σ'²))) ≥ 0.39/σ². it gives at most 2.1·10^5·σ²·h².

small cells: the rest, whose preimages lie in |x| ≤ 9.3σ'h. (P − Q)²/Q ≤ P²/Q + Q. the Q sum to at most (9.3σ'h)² = 86.5·σ'²·h². a small cell with no grid point contributes only its Q. one with a grid point g has A_c ≥ |g|²/(4.5σ'²) and n_c·h² ≤ A_c + 20·L_c·h + 20h², so P_c²/Q_c ≤ (3/π)(A_c + 400·h²·L_c²/A_c + 400·h⁴/A_c). the first sums to 3·86.5·σ'²·h², the second is covered by taking 823 in place of 441 against the sum of L_c²/A_c above, and the third is at most (1200/π)·4.5·σ'²·h²·Σ 1/|m|² over 0 < |m| ≤ 9.3σ' in Z², which is at most 4·10^5·σ²·h².

## total

    Σ_c (P_c − Q_c)²/Q_c ≤ (2/π)·1.01·(823·1.75·10^6 + 2.1·10^5 + 81π)·σ²·h² + 5·10^5·σ²·h² < 2^30·σ²·h².

at σ² = 2^41 this is 2^-55 a pair and at σ² = 2^12 it is 2^-84. a signature draws 1152 pairs at σ² = 2^41, so over 2^20 signatures the χ² distance of everything the signer samples from the ideal is at most 2^-24.8 and the statistical distance at most half its square root, 2^-13.4.

`polar_dist.py` measures 2^4·σ²·h² at b from 12 to 15, against 2^30 here. on that figure the same two numbers are 2^-49 and 2^-25.5. the gap is that (1) charges every boundary square a full h² with one sign.

with inputs of 128 bits, h = 2^-127 and the bound is 2^-183 a pair at σ² = 2^41, 2^-153 over 2^20 signatures and 2^-77 in statistical distance. the argument does not use b except through h and R_h, which becomes 18.8σ' and moves the constant to about 2^32. ctgauss takes 64-bit inputs.
