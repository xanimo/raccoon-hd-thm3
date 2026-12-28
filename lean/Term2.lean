/-
One term of the χ² sum in closed form, for `sampler-distance.md`.

For a cell with least and greatest radius a and b, K = 1 + b²/(2w) + b²/a², Λ = φ(a²)·K,
U = exp(−a²/(2w))/(2w), area A between exp(−b²/(2w))/(2w) and (1 + 2δ)²·U, and V at least
exp((b² − a²)/(2w)): `lam_sq_over_A` gives Λ²/A ≤ 2wV·K²/a². `cell_term_hit` bounds the term
of a cell from the count of `cell_gap`, with Bβ standing for (17h²)²/A. `cell_term_unhit`
bounds the term of a cell with no grid point by the same Λ part and 57·h²·a²/w.
-/
import Polar
import Term

noncomputable section

theorem phi_sq (w : ℝ) {t : ℝ} (ht : 0 < t) : phi w t ^ 2 = Real.exp (-t / (2 * w)) / t := by
  unfold phi
  rw [div_pow, Real.sq_sqrt ht.le, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem U_le {w a b A V : ℝ} (hw : 0 < w)
    (hA1 : Real.exp (-b ^ 2 / (2 * w)) / (2 * w) ≤ A)
    (hV : Real.exp ((b ^ 2 - a ^ 2) / (2 * w)) ≤ V) :
    Real.exp (-a ^ 2 / (2 * w)) / (2 * w) ≤ V * A := by
  have h2w : 0 < 2 * w := by positivity
  have e : Real.exp (-a ^ 2 / (2 * w))
      = Real.exp ((b ^ 2 - a ^ 2) / (2 * w)) * Real.exp (-b ^ 2 / (2 * w)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hV0 : 0 ≤ V := (Real.exp_pos _).le.trans hV
  have h1 : Real.exp (-a ^ 2 / (2 * w)) ≤ V * Real.exp (-b ^ 2 / (2 * w)) := by
    rw [e]
    exact mul_le_mul_of_nonneg_right hV (Real.exp_pos _).le
  calc Real.exp (-a ^ 2 / (2 * w)) / (2 * w)
      ≤ V * Real.exp (-b ^ 2 / (2 * w)) / (2 * w) := div_le_div_of_nonneg_right h1 h2w.le
    _ = V * (Real.exp (-b ^ 2 / (2 * w)) / (2 * w)) := by ring
    _ ≤ V * A := mul_le_mul_of_nonneg_left hA1 hV0

theorem lam_sq_over_A {w a b A V : ℝ} (hw : 0 < w) (ha : 0 < a) (hA : 0 < A)
    (hA1 : Real.exp (-b ^ 2 / (2 * w)) / (2 * w) ≤ A)
    (hV : Real.exp ((b ^ 2 - a ^ 2) / (2 * w)) ≤ V) :
    (phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2)) ^ 2 / A
      ≤ 2 * w * V * ((1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) ^ 2 / a ^ 2) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hU := U_le hw hA1 hV
  have hphi : phi w (a ^ 2) ^ 2 ≤ 2 * w * V * A / a ^ 2 := by
    rw [phi_sq w ha2, div_le_div_iff_of_pos_right ha2]
    have h2w : 0 < 2 * w := by positivity
    have := (div_le_iff₀ h2w).mp hU
    linarith
  rw [mul_pow, div_le_iff₀ hA]
  have hK : 0 ≤ (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) ^ 2 := sq_nonneg _
  calc phi w (a ^ 2) ^ 2 * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) ^ 2
      ≤ 2 * w * V * A / a ^ 2 * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hphi hK
    _ = 2 * w * V * ((1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) ^ 2 / a ^ 2) * A := by
        field_simp

/-- The term of a cell from the count of `cell_gap`. -/
theorem cell_term_hit {n nD h A ε η w a b V δ Bβ : ℝ} (hw : 0 < w) (ha : 0 < a) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hA : 0 < A) (hε : |ε| < 1) (hD : nD * h ^ 2 = Real.pi * (1 + ε)) (hη : 0 < η)
    (hA1 : Real.exp (-b ^ 2 / (2 * w)) / (2 * w) ≤ A)
    (hV : Real.exp ((b ^ 2 - a ^ 2) / (2 * w)) ≤ V)
    (hB : (17 * h ^ 2) ^ 2 / A ≤ Bβ)
    (hd : |n * h ^ 2 - A| ≤ 16 * (1 + 2 * δ)
        * (phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2)) * h
        + 17 * h ^ 2 + Real.exp (-a ^ 2 / (2 * w)) / (2 * w) * (8 * δ)) :
    (n / nD - A / Real.pi) ^ 2 / (A / Real.pi)
      ≤ 2 / (Real.pi * (1 - |ε|) ^ 2)
        * ((1 + η) * ((16 * (1 + 2 * δ) * h) ^ 2
              * (2 * w * V * ((1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) ^ 2 / a ^ 2)))
            + 2 * (1 + 1 / η) * (Bβ + 64 * δ ^ 2 * V ^ 2 * A) + ε ^ 2 * A) := by
  set Λ := phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) with hΛ
  set U := Real.exp (-a ^ 2 / (2 * w)) / (2 * w) with hU
  have hΛ0 : 0 ≤ Λ := mul_nonneg (phi_pos w (by positivity)).le (by positivity)
  have hU0 : 0 ≤ U := div_nonneg (Real.exp_pos _).le (by positivity)
  have hUV : U ≤ V * A := U_le hw hA1 hV
  have hV0 : 0 ≤ V := (Real.exp_pos _).le.trans hV
  have ht := hit_term (α := 16 * (1 + 2 * δ) * Λ * h) (β := 17 * h ^ 2) (γ := U * (8 * δ))
    hA hε hD hη (by positivity) (by positivity) (by positivity) hd
  refine ht.trans ?_
  have hpos : 0 < 2 / (Real.pi * (1 - |ε|) ^ 2) := by
    have : 0 < 1 - |ε| := by linarith
    have := Real.pi_pos
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  have e1 : (16 * (1 + 2 * δ) * Λ * h) ^ 2 / A
      ≤ (16 * (1 + 2 * δ) * h) ^ 2
        * (2 * w * V * ((1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) ^ 2 / a ^ 2)) := by
    have := lam_sq_over_A hw ha hA hA1 hV
    have e : (16 * (1 + 2 * δ) * Λ * h) ^ 2 / A = (16 * (1 + 2 * δ) * h) ^ 2 * (Λ ^ 2 / A) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have e3 : (U * (8 * δ)) ^ 2 / A ≤ 64 * δ ^ 2 * V ^ 2 * A := by
    rw [div_le_iff₀ hA]
    have : U ^ 2 ≤ (V * A) ^ 2 := pow_le_pow_left₀ hU0 hUV 2
    nlinarith [sq_nonneg δ, mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 64 * δ ^ 2)]
  have hsum : ((1 + η) * (16 * (1 + 2 * δ) * Λ * h) ^ 2
        + 2 * (1 + 1 / η) * ((17 * h ^ 2) ^ 2 + (U * (8 * δ)) ^ 2)) / A
      = (1 + η) * ((16 * (1 + 2 * δ) * Λ * h) ^ 2 / A)
        + 2 * (1 + 1 / η) * ((17 * h ^ 2) ^ 2 / A + (U * (8 * δ)) ^ 2 / A) := by
    field_simp
  rw [hsum]
  have m1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 1 + η)
  have m2 := mul_le_mul_of_nonneg_left (add_le_add hB e3)
    (by positivity : (0 : ℝ) ≤ 2 * (1 + 1 / η))
  linarith

/-- The term of a cell with no grid point. -/
theorem cell_term_unhit {nD h A w a b V δ : ℝ} (hw : 0 < w) (ha : 0 < a) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hA : 0 < A)
    (hA1 : Real.exp (-b ^ 2 / (2 * w)) / (2 * w) ≤ A)
    (hA2 : A ≤ Real.exp (-a ^ 2 / (2 * w)) / (2 * w) * (1 + 2 * δ) ^ 2)
    (hV : Real.exp ((b ^ 2 - a ^ 2) / (2 * w)) ≤ V) (hκ : 8 * δ * V ≤ 1 / 100)
    (hd : |0 * h ^ 2 - A| ≤ 16 * (1 + 2 * δ)
        * (phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2)) * h
        + 17 * h ^ 2 + Real.exp (-a ^ 2 / (2 * w)) / (2 * w) * (8 * δ)) :
    (0 / nD - A / Real.pi) ^ 2 / (A / Real.pi)
      ≤ 1 / Real.pi * (13 / 10 * ((16 * (1 + 2 * δ) * h) ^ 2
            * (2 * w * V * ((1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) ^ 2 / a ^ 2)))
          + 57 * h ^ 2 * a ^ 2 / w) := by
  rw [unhit_term hA]
  have hpi := Real.pi_pos
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set K := 1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2 with hK
  set Λ := phi w (a ^ 2) * K with hΛ
  set U := Real.exp (-a ^ 2 / (2 * w)) / (2 * w) with hU
  have ha2 : 0 < a ^ 2 := by positivity
  have hK1 : 1 ≤ K := by
    have : 0 ≤ b ^ 2 / (2 * w) := by positivity
    have : 0 ≤ b ^ 2 / a ^ 2 := by positivity
    rw [hK]
    linarith
  have hphi0 := phi_pos w ha2
  have hΛ0 : 0 < Λ := mul_pos hphi0 (by linarith)
  have hU0 : 0 ≤ U := div_nonneg (Real.exp_pos _).le (by positivity)
  have hUV : U ≤ V * A := U_le hw hA1 hV
  have hlam := lam_sq_over_A hw ha hA hA1 hV
  have hT1 : 0 ≤ (16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * V * (K ^ 2 / a ^ 2)) := by
    have hV0 : 0 ≤ V := (Real.exp_pos _).le.trans hV
    positivity
  have hT2 : 0 ≤ 57 * h ^ 2 * a ^ 2 / w := by positivity
  rw [zero_mul, zero_sub, abs_neg, abs_of_pos hA] at hd
  have hγ : U * (8 * δ) ≤ A / 100 := by
    have := mul_le_mul_of_nonneg_right hUV (by positivity : (0 : ℝ) ≤ 8 * δ)
    nlinarith
  by_cases hc : 170 * h ^ 2 ≤ 16 * (1 + 2 * δ) * Λ * h
  · -- the Λ term carries the count
    have hAα : A ≤ 112 / 100 * (16 * (1 + 2 * δ) * Λ * h) := by linarith
    have hα0 : 0 ≤ 16 * (1 + 2 * δ) * Λ * h := by positivity
    have hAA : A * A ≤ 13 / 10 * (16 * (1 + 2 * δ) * Λ * h) ^ 2 := by
      nlinarith [mul_le_mul hAα hAα hA.le (by positivity)]
    have e : (16 * (1 + 2 * δ) * Λ * h) ^ 2 = (16 * (1 + 2 * δ) * h) ^ 2 * (Λ ^ 2 / A) * A := by
      field_simp
    have hle : (16 * (1 + 2 * δ) * h) ^ 2 * (Λ ^ 2 / A)
        ≤ (16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * V * (K ^ 2 / a ^ 2)) :=
      mul_le_mul_of_nonneg_left hlam (sq_nonneg _)
    have : A * A ≤ 13 / 10 * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * V * (K ^ 2 / a ^ 2))) * A := by
      rw [e] at hAA
      nlinarith [mul_le_mul_of_nonneg_right hle hA.le]
    have := le_of_mul_le_mul_right this hA
    linarith
  · -- Λ is small, so the cell is
    push Not at hc
    have hΛs : (1 + 2 * δ) * Λ < 170 / 16 * h := by
      have : 16 * ((1 + 2 * δ) * Λ) * h < 170 * h * h := by nlinarith
      have := lt_of_mul_lt_mul_right this hh.le
      linarith
    have hUe : U = phi w (a ^ 2) ^ 2 * a ^ 2 / (2 * w) := by
      rw [phi_sq w ha2, hU]
      field_simp
    have hphiΛ : phi w (a ^ 2) ≤ Λ := by
      rw [hΛ]
      nlinarith
    have h1 : phi w (a ^ 2) ^ 2 * (1 + 2 * δ) ^ 2 ≤ (170 / 16 * h) ^ 2 := by
      have hx : phi w (a ^ 2) * (1 + 2 * δ) ≤ 170 / 16 * h := by nlinarith
      have := pow_le_pow_left₀ (by positivity : 0 ≤ phi w (a ^ 2) * (1 + 2 * δ)) hx 2
      rwa [mul_pow] at this
    have h2 : A ≤ (170 / 16 * h) ^ 2 * a ^ 2 / (2 * w) := by
      refine hA2.trans ?_
      rw [hUe]
      have h2w : 0 < 2 * w := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h2w]
      have hm := mul_le_mul_of_nonneg_right h1 ha2.le
      refine le_trans (le_of_eq ?_) hm
      ring
    have h3 : (170 / 16 * h) ^ 2 * a ^ 2 / (2 * w) ≤ 57 * h ^ 2 * a ^ 2 / w := by
      have e1 : (170 / 16 * h) ^ 2 * a ^ 2 / (2 * w) = 28900 / 512 * (h ^ 2 * a ^ 2 / w) := by
        field_simp
        ring
      have e2 : 57 * h ^ 2 * a ^ 2 / w = 57 * (h ^ 2 * a ^ 2 / w) := by ring
      have p : 0 ≤ h ^ 2 * a ^ 2 / w := by positivity
      rw [e1, e2]
      linarith
    exact (h2.trans h3).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) hT1))

end

#print axioms lam_sq_over_A
#print axioms cell_term_hit
#print axioms cell_term_unhit
