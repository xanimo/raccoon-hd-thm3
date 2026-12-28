/-
The sum over cells of the lipschitz part, for `sampler-distance.md`.

For a cell c ≠ 0 with coordinates in [−M, M] and δ ≤ 1/1000, `G_cell` bounds
(1 + b²/(2w) + b²/a²)²/a², with a² = `aa2 δ c` and b² = `bb2 δ c`, by
(1 + q)²·(804/100)/(c₁² + c₂²) + (1 + q)·q/w + q·(M + 1/2 + δ)²/(2w²) with q = 1811/100.
`sum_G` sums that over the box with `lat_sum`.
-/
import Radii
import Lat

open Finset

noncomputable section

def boxI (M : ℕ) : Finset (ℤ × ℤ) := Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M

theorem boxI_abs {M : ℕ} {c : ℤ × ℤ} (hc : c ∈ boxI M) :
    |(c.1 : ℝ)| ≤ M ∧ |(c.2 : ℝ)| ≤ M := by
  simp only [boxI, mem_product, mem_Icc] at hc
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hc
  have b1 : (-(M : ℝ)) ≤ c.1 := by exact_mod_cast a1
  have b2 : (c.1 : ℝ) ≤ M := by exact_mod_cast a2
  have b3 : (-(M : ℝ)) ≤ c.2 := by exact_mod_cast a3
  have b4 : (c.2 : ℝ) ≤ M := by exact_mod_cast a4
  exact ⟨abs_le.mpr ⟨b1, b2⟩, abs_le.mpr ⟨b3, b4⟩⟩

theorem boxI_card (M : ℕ) : ((boxI M).card : ℝ) = (2 * M + 1) ^ 2 := by
  simp only [boxI, card_product, Int.card_Icc]
  have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [this]
  push_cast
  ring

/-- The facts about one cell c ≠ 0 of the box that the sums use. -/
theorem cell_facts {M : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {c : ℤ × ℤ}
    (hc : c ∈ boxI M) (hc0 : c ≠ 0) :
    0 < aa2 δ c ∧ bb2 δ c ≤ 1811 / 100 * aa2 δ c ∧ bb2 δ c ≤ 2 * (M + (1 / 2 + δ)) ^ 2 ∧
      (c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 ≤ 804 / 100 * aa2 δ c ∧
      0 < (c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 := by
  obtain ⟨m1, m2⟩ := boxI_abs hc
  set K := max |(c.1 : ℝ)| |(c.2 : ℝ)| with hK
  have h1 : |(c.1 : ℝ)| ≤ K := le_max_left _ _
  have h2 : |(c.2 : ℝ)| ≤ K := le_max_right _ _
  have he : |(c.1 : ℝ)| = K ∨ |(c.2 : ℝ)| = K := by
    rcases max_cases |(c.1 : ℝ)| |(c.2 : ℝ)| with ⟨e, _⟩ | ⟨e, _⟩
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hKM : K ≤ M := max_le m1 m2
  have hK1 : 1 ≤ K := by
    have one : ∀ j : ℤ, j ≠ 0 → (1 : ℝ) ≤ |(j : ℝ)| := fun j hj => by
      have := Int.one_le_abs hj
      exact_mod_cast this
    by_cases z : c.1 = 0
    · have : c.2 ≠ 0 := fun z2 => hc0 (Prod.ext z z2)
      exact (one _ this).trans h2
    · exact (one _ z).trans h1
  have hlo := aa_lower (δ := δ) c (by linarith) he
  have hup := bb_upper hδ0 c h1 h2
  have hKe : 0 < K - (1 / 2 + δ) := by linarith
  have hpos : 0 < aa2 δ c := lt_of_lt_of_le (by positivity) hlo
  have hr : K + (1 / 2 + δ) ≤ 3009 / 1000 * (K - (1 / 2 + δ)) := by linarith
  have hsq : (K + (1 / 2 + δ)) ^ 2 ≤ (3009 / 1000 * (K - (1 / 2 + δ))) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hr 2
  have s1 : (c.1 : ℝ) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have s2 : (c.2 : ℝ) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hK499 : 499 / 1000 * K ≤ K - (1 / 2 + δ) := by linarith
  have hsq2 : (499 / 1000 * K) ^ 2 ≤ (K - (1 / 2 + δ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hK499 2
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have : (K + (1 / 2 + δ)) ^ 2 ≤ (M + (1 / 2 + δ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · nlinarith
  · by_contra hn
    have z1 : (c.1 : ℝ) = 0 := by nlinarith [sq_nonneg (c.1 : ℝ), sq_nonneg (c.2 : ℝ)]
    have z2 : (c.2 : ℝ) = 0 := by nlinarith [sq_nonneg (c.1 : ℝ), sq_nonneg (c.2 : ℝ)]
    exact hc0 (Prod.ext (by exact_mod_cast z1) (by exact_mod_cast z2))

/-- The lipschitz part of one cell. -/
theorem G_split {x y w q N2 B : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hw : 0 < w) (hq : y ≤ q * x)
    (hN : 0 < N2) (hNx : N2 ≤ 804 / 100 * x) (hB : y ≤ 2 * B) :
    (1 + y / (2 * w) + y / x) ^ 2 / x
      ≤ (1 + q) ^ 2 * (804 / 100) / N2 + (1 + q) * q / w + q * B / (2 * w ^ 2) := by
  have hr0 : 0 ≤ y / x := div_nonneg hy hx.le
  have hr : y / x ≤ q := (div_le_iff₀ hx).mpr hq
  have hq0 : 0 ≤ q := hr0.trans hr
  have e : (1 + y / (2 * w) + y / x) ^ 2 / x
      = (1 + y / x) ^ 2 / x + (1 + y / x) * (y / x) / w + y / x * y / (4 * w ^ 2) := by
    field_simp
    ring
  rw [e]
  have t1 : (1 + y / x) ^ 2 / x ≤ (1 + q) ^ 2 * (804 / 100) / N2 := by
    rw [div_le_div_iff₀ hx hN]
    have a1 : (1 + y / x) ^ 2 ≤ (1 + q) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (1 + y / x) ^ 2 * N2 ≤ (1 + q) ^ 2 * (804 / 100 * x) :=
          mul_le_mul a1 hNx hN.le (sq_nonneg _)
      _ = (1 + q) ^ 2 * (804 / 100) * x := by ring
  have t2 : (1 + y / x) * (y / x) / w ≤ (1 + q) * q / w :=
    div_le_div_of_nonneg_right (mul_le_mul (by linarith) hr hr0 (by linarith)) hw.le
  have t3 : y / x * y / (4 * w ^ 2) ≤ q * B / (2 * w ^ 2) := by
    have hw2 : 0 < w ^ 2 := by positivity
    have hB0 : 0 ≤ B := by linarith
    have : y / x * y ≤ q * (2 * B) := mul_le_mul hr hB hy hq0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right this hw2.le]
  linarith

theorem G_cell {M : ℕ} {w δ : ℝ} (hw : 0 < w) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {c : ℤ × ℤ}
    (hc : c ∈ boxI M) (hc0 : c ≠ 0) :
    (1 + bb2 δ c / (2 * w) + bb2 δ c / aa2 δ c) ^ 2 / aa2 δ c
      ≤ (1 + 1811 / 100) ^ 2 * (804 / 100) * (1 / ((c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2))
        + ((1 + 1811 / 100) * (1811 / 100) / w
          + 1811 / 100 * (M + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := cell_facts hδ0 hδ hc hc0
  have hy : 0 ≤ bb2 δ c := by unfold bb2; positivity
  have := G_split f1 hy hw f2 f5 f4 f3
  rw [mul_one_div, ← add_assoc]
  exact this

/-- The sum of the lipschitz part over the cells of the box other than 0. -/
theorem sum_G (M : ℕ) {w δ : ℝ} (hw : 0 < w) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) :
    ∑ c ∈ (boxI M).filter (fun c : ℤ × ℤ => c ≠ 0),
        (1 + bb2 δ c / (2 * w) + bb2 δ c / aa2 δ c) ^ 2 / aa2 δ c
      ≤ (1 + 1811 / 100) ^ 2 * (804 / 100) * (4 * Hn M + 2 * Hn M ^ 2)
        + (2 * M + 1) ^ 2 * ((1 + 1811 / 100) * (1811 / 100) / w
          + 1811 / 100 * (M + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)) := by
  refine (sum_le_sum fun c hc =>
    G_cell hw hδ0 hδ (mem_filter.mp hc).1 (mem_filter.mp hc).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hl := lat_sum M
  have hcard : (((boxI M).filter (fun c : ℤ × ℤ => c ≠ 0)).card : ℝ) ≤ (2 * M + 1) ^ 2 := by
    rw [← boxI_card]
    exact_mod_cast card_le_card (filter_subset _ _)
  have hnn : 0 ≤ (1 + 1811 / 100) * (1811 / 100) / w
      + 1811 / 100 * ((M : ℝ) + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hl
    (by positivity : (0 : ℝ) ≤ (1 + 1811 / 100) ^ 2 * (804 / 100))
  have h2 := mul_le_mul_of_nonneg_right hcard hnn
  exact add_le_add h1 h2

end

#print axioms cell_facts
#print axioms sum_G
