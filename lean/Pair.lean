/-
The pieces that join the sum over cells into Σ P²/Q, for `sampler-distance.md`.

`chi_split`: Σ P²/Q ≤ 1 + Σ (P − Q)²/Q + r when Σ P = 1 and 1 − Σ Q ≤ r.
`zero_area`: the preimage of the cell 0 has area at least exp(−1/(8w))/(16w).
`zero_term`: the term of the cell 0 from a bound D on |m·h² − A|.
-/
import Zero
import Chi

open MeasureTheory Set

noncomputable section

theorem chi_split {α : Type*} (T : Finset α) (P Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c)
    (hP1 : ∑ c ∈ T, P c = 1) {r : ℝ} (hr : 1 - ∑ c ∈ T, Q c ≤ r) :
    ∑ c ∈ T, P c ^ 2 / Q c ≤ 1 + ∑ c ∈ T, (P c - Q c) ^ 2 / Q c + r := by
  have e : ∑ c ∈ T, P c ^ 2 / Q c
      = ∑ c ∈ T, ((P c - Q c) ^ 2 / Q c + 2 * P c - Q c) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have := (hQ c hc).ne'
    field_simp
    ring
  rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP1]
  linarith

theorem zero_area {w : ℝ} (hw : 0 < w) :
    Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * w)) / (2 * w) * (1 / 8)
      ≤ (volume (pre w (cell 0))).toReal := by
  set S : Set (ℝ × ℝ) := Icc (1 / 8 : ℝ) (3 / 8) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4) with hS
  have hm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hv : volume S = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / 2) := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    congr 2 <;> norm_num
  have hfin : volume S ≠ ⊤ := by
    rw [hv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hvr : (volume S).toReal = 1 / 8 := by
    rw [hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hb := (area_bounds hw hm hfin (a := 1 / 8) (b := 1 / 2) (by norm_num) fun y hy => by
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hy
    unfold nsq
    constructor
    · nlinarith [sq_nonneg y.2]
    · nlinarith [sq_nonneg (y.2 + 1 / 4), sq_nonneg (y.2 - 1 / 4)]).1
  rw [hvr, ← pre_set] at hb
  refine hb.trans (ENNReal.toReal_mono (pre_fin' w _) (measure_mono ?_))
  refine inter_subset_inter_right _ (preimage_mono ?_)
  rintro y ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

theorem zero_term {h w ε nD D m A : ℝ} (hw : 0 < w) (hε : |ε| < 1)
    (hD : nD * h ^ 2 = Real.pi * (1 + ε))
    (hA : Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * w)) / (2 * w) * (1 / 8) ≤ A)
    (hd : |m * h ^ 2 - A| ≤ D) :
    (m / nD - A / Real.pi) ^ 2 / (A / Real.pi)
      ≤ 2 / (Real.pi * (1 - |ε|) ^ 2)
        * (D ^ 2 * (16 * w * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w))) + ε ^ 2 * A) := by
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA
  refine (cell_alg m nD h A ε hApos hε hD).trans ?_
  have hpi := Real.pi_pos
  have h1e : 0 < 1 - |ε| := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsq : (m * h ^ 2 - A) ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hinv : 1 ≤ A * (16 * w * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w))) := by
    have hE : Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * w)) * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w))
        = 1 := by
      rw [← Real.exp_add]
      have : -(1 / 2 : ℝ) ^ 2 / (2 * w) + (1 / 2 : ℝ) ^ 2 / (2 * w) = 0 := by ring
      rw [this, Real.exp_zero]
    have hk : 0 ≤ 16 * w * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w)) := by positivity
    have := mul_le_mul_of_nonneg_right hA hk
    refine le_trans (le_of_eq ?_) this
    have e : Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * w)) / (2 * w) * (1 / 8)
          * (16 * w * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w)))
        = Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * w)) * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w)) := by
      field_simp
      ring
    rw [e, hE]
  have h1 : (m * h ^ 2 - A) ^ 2 / A
      ≤ D ^ 2 * (16 * w * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w))) := by
    rw [div_le_iff₀ hApos]
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg _
    calc (m * h ^ 2 - A) ^ 2 ≤ D ^ 2 * 1 := by linarith
      _ ≤ D ^ 2 * (A * (16 * w * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w)))) :=
          mul_le_mul_of_nonneg_left hinv hD2
      _ = D ^ 2 * (16 * w * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w))) * A := by ring
  linarith

end

#print axioms chi_split
#print axioms zero_area
#print axioms zero_term
