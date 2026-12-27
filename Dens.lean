/-
The ideal weight of a set is at most its area over 2πw.

`psi_det`: the inverse of the polar map has a derivative of determinant −exp(−|y|²/2w)/2w
away from 0. `pre_le`: so the part of the disc that the polar map sends into S has area at
most that of S over 2w.
-/
import Rest

open MeasureTheory Set

theorem det_prod (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  have h := LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd]

theorem psi_det {w : ℝ} (hw : 0 < w) {y : ℝ × ℝ} (hy : 0 < nsq y) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (psi w) L y
      ∧ L.det = -(Real.exp (-nsq y / (2 * w)) / (2 * w)) := by
  have hN : HasFDerivAt nsq _ y :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).pow 2).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).pow 2)
  have hp := (phi_deriv hw hy).comp_hasFDerivAt y hN
  have h1 := hp.mul (hasFDerivAt_fst (𝕜 := ℝ) (p := y))
  have h2 := hp.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  refine ⟨_, h1.prodMk h2, ?_⟩
  rw [det_prod]
  have ht : nsq y ≠ 0 := hy.ne'
  have hsq : phi w (nsq y) ^ 2 = Real.exp (-nsq y / (2 * w)) / nsq y := by
    unfold phi
    rw [div_pow, Real.sq_sqrt hy.le, ← Real.exp_natCast_mul]
    congr 2
    field_simp
    ring
  simp
  have e : Real.exp (-nsq y / (2 * w)) = phi w (nsq y) ^ 2 * nsq y := by
    rw [hsq]; field_simp
  rw [e]
  unfold nsq at ht ⊢
  field_simp
  ring

theorem pre_le {w : ℝ} (hw : 0 < w) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume (pre w S) ≤ ENNReal.ofReal (1 / (2 * w)) * volume S := by
  have hs : MeasurableSet (S \ {0}) := hS.diff (measurableSet_singleton 0)
  have hsub : pre w S ⊆ psi w '' (S \ {0}) := by
    intro x hx
    obtain ⟨⟨h0, h1⟩, hy⟩ := hx
    refine ⟨ymap w x, ⟨hy, fun h => ?_⟩, psi_ymap hw h0 h1⟩
    have e := psi_ymap hw h0 h1
    rw [mem_singleton_iff.mp h] at e
    have : x = 0 := by
      rw [← e]
      simp [psi]
    rw [this] at h0
    simp [nsq] at h0
  have hd : ∀ y ∈ S \ {0}, HasFDerivWithinAt (psi w) (fderiv ℝ (psi w) y) (S \ {0}) y := by
    intro y hy
    obtain ⟨L, hL, -⟩ := psi_det hw (nsq_pos_of_ne hy.2)
    rw [hL.fderiv]
    exact hL.hasFDerivWithinAt
  calc volume (pre w S) ≤ volume (psi w '' (S \ {0})) := measure_mono hsub
    _ ≤ ∫⁻ y in S \ {0}, ENNReal.ofReal |(fderiv ℝ (psi w) y).det| :=
        addHaar_image_le_lintegral_abs_det_fderiv volume hs hd
    _ ≤ ∫⁻ _y in S \ {0}, ENNReal.ofReal (1 / (2 * w)) := by
        refine setLIntegral_mono measurable_const fun y hy => ?_
        obtain ⟨L, hL, hdet⟩ := psi_det hw (nsq_pos_of_ne hy.2)
        rw [hL.fderiv, hdet, abs_neg, abs_of_nonneg (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_div_iff_of_pos_right (by positivity)]
        exact Real.exp_le_one_iff.mpr (by
          have := (nsq_pos_of_ne hy.2).le
          apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
    _ = ENNReal.ofReal (1 / (2 * w)) * volume (S \ {0}) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (1 / (2 * w)) * volume S := by
        gcongr
        exact sdiff_subset

theorem cell_volume (c : ℤ × ℤ) : volume (cell c) = 1 := by
  unfold cell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have e1 : (c.1 : ℝ) + 1 / 2 - (c.1 - 1 / 2) = 1 := by ring
  have e2 : (c.2 : ℝ) + 1 / 2 - (c.2 - 1 / 2) = 1 := by ring
  rw [e1, e2]
  simp

/-- The ideal weight of one cell. -/
theorem Qid_le {w : ℝ} (hw : 0 < w) (c : ℤ × ℤ) :
    (volume (pre w (cell c))).toReal / Real.pi ≤ 1 / (2 * Real.pi * w) := by
  have hm : MeasurableSet (cell c) := measurableSet_Ico.prod measurableSet_Ico
  have h := pre_le hw hm
  rw [cell_volume, mul_one] at h
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  calc (volume (pre w (cell c))).toReal / Real.pi ≤ 1 / (2 * w) / Real.pi := by gcongr
    _ = 1 / (2 * Real.pi * w) := by
        field_simp

#print axioms Qid_le
