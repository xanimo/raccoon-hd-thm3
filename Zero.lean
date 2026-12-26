/-
The count for the cell 0 of `sampler-distance.md`.

`zero_dev`: for a measurable C between the squares of half side 1/2 − δ and 1/2 + δ about 0,
a count m between the counts of the preimages of the two squares has m·h² within
h²·(16n + 16n' + 1) + 8δ·exp(−a²/(2w))/(2w) of the area of `pre w C`, with a = 1/2 − δ.
-/
import Rest

open MeasureTheory Set

noncomputable section

theorem pre_set (w : ℝ) (S : Set (ℝ × ℝ)) :
    pre w S = {x | 0 < nsq x ∧ nsq x < 1 ∧ ymap w x ∈ S} := by
  ext x
  simp [pre, and_assoc]

/-- The closed square of half side e about 0. -/
def sqr (e : ℝ) : Set (ℝ × ℝ) := Icc (-e) e ×ˢ Icc (-e) e

theorem sqr_volume {e : ℝ} (he : 0 ≤ e) : (volume (sqr e)).toReal = (2 * e) ^ 2 := by
  unfold sqr
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith)]
  ring

theorem sqr_fin (e : ℝ) : volume (sqr e) ≠ ⊤ := by
  unfold sqr
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem sqr_side {e : ℝ} {y : ℝ × ℝ} (hy : y ∈ sqr e)
    (hs : y.1 = -e ∨ y.1 = e ∨ y.2 = -e ∨ y.2 = e) : e ^ 2 ≤ nsq y ∧ nsq y ≤ 2 * e ^ 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hy
  have u1 : y.1 ^ 2 ≤ e ^ 2 := sq_le_sq' a1 a2
  have u2 : y.2 ^ 2 ≤ e ^ 2 := sq_le_sq' a3 a4
  unfold nsq
  refine ⟨?_, by linarith⟩
  rcases hs with s | s | s | s
  · rw [s]; nlinarith [sq_nonneg y.2]
  · rw [s]; nlinarith [sq_nonneg y.2]
  · rw [s]; nlinarith [sq_nonneg y.1]
  · rw [s]; nlinarith [sq_nonneg y.1]

open Classical in
theorem zero_dev {h w : ℝ} (hh : 0 < h) (hw : 0 < w) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    {C : Set (ℝ × ℝ)} (hMC : sqr (1 / 2 - δ) ⊆ C) (hCP : C ⊆ sqr (1 / 2 + δ))
    {n : ℕ} (hn : 0 < n)
    (hd : phi w ((1 / 2 - δ) ^ 2)
      * (1 + (1 + 2 * δ) ^ 2 / (2 * w) + (1 + 2 * δ) ^ 2 / (1 / 2 - δ) ^ 2)
      * ((1 + 2 * δ) / n) ≤ h)
    {n' : ℕ} (hn' : 0 < n') (hnh : (1 - -1 : ℝ) / n' ≤ h) (I : Finset (ℤ × ℤ))
    (hsub : {x : ℝ × ℝ | nsq x < 1} ⊆ ⋃ k ∈ I, gsq h k) {m : ℝ}
    (hm1 : (cnt h I (pre w (sqr (1 / 2 - δ))) : ℝ) ≤ m)
    (hm2 : m ≤ cnt h I (pre w (sqr (1 / 2 + δ)))) :
    |m * h ^ 2 - (volume (pre w C)).toReal|
      ≤ h ^ 2 * (16 * n + 16 * n' + 1)
        + Real.exp (-(1 / 2 - δ) ^ 2 / (2 * w)) / (2 * w) * (8 * δ) := by
  set a := 1 / 2 - δ with ha
  set b := 1 + 2 * δ with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hΛ0 : 0 ≤ phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) :=
    mul_nonneg (phi_pos w (by positivity)).le (by positivity)
  have hab : 2 * (1 / 2 + δ) ^ 2 ≤ b ^ 2 := by rw [hb]; nlinarith
  have haP : a ^ 2 ≤ (1 / 2 + δ) ^ 2 := by rw [ha]; nlinarith
  -- the two squares
  have kP : |((cnt h I (pre w (sqr (1 / 2 + δ))) : ℕ) : ℝ) * h ^ 2
      - (volume (pre w (sqr (1 / 2 + δ)))).toReal| ≤ h ^ 2 * (16 * n + 16 * n' + 1) := by
    have := zero_count hh hw (p := (-(1 / 2 + δ), -(1 / 2 + δ))) (q := (1 / 2 + δ, 1 / 2 + δ))
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith) ha0 hb0
      (fun y hy hs => by
        have := sqr_side (e := 1 / 2 + δ) hy hs
        exact ⟨by linarith, by linarith⟩) hn
      (by
        have e : ((1 / 2 + δ, 1 / 2 + δ) : ℝ × ℝ).1 - ((-(1 / 2 + δ), -(1 / 2 + δ)) : ℝ × ℝ).1
            = 1 + 2 * δ := by simp; ring
        rw [e]; exact hd)
      (by
        have e : ((1 / 2 + δ, 1 / 2 + δ) : ℝ × ℝ).2 - ((-(1 / 2 + δ), -(1 / 2 + δ)) : ℝ × ℝ).2
            = 1 + 2 * δ := by simp; ring
        rw [e]; exact hd)
      hn' hnh I hsub
    convert this using 3
    · unfold cnt pre sqr
      congr
    · rfl
  have hdM : phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) * ((1 - 2 * δ) / n) ≤ h :=
    le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) hn0.le) hΛ0) hd
  have kM : |((cnt h I (pre w (sqr (1 / 2 - δ))) : ℕ) : ℝ) * h ^ 2
      - (volume (pre w (sqr (1 / 2 - δ)))).toReal| ≤ h ^ 2 * (16 * n + 16 * n' + 1) := by
    have := zero_count hh hw (p := (-(1 / 2 - δ), -(1 / 2 - δ))) (q := (1 / 2 - δ, 1 / 2 - δ))
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith) ha0 hb0
      (fun y hy hs => by
        have := sqr_side (e := 1 / 2 - δ) hy hs
        refine ⟨this.1, ?_⟩
        have : (1 / 2 - δ) ^ 2 ≤ (1 / 2 + δ) ^ 2 := haP
        linarith) hn
      (by
        have e : ((1 / 2 - δ, 1 / 2 - δ) : ℝ × ℝ).1 - ((-(1 / 2 - δ), -(1 / 2 - δ)) : ℝ × ℝ).1
            = 1 - 2 * δ := by simp; ring
        rw [e]; exact hdM)
      (by
        have e : ((1 / 2 - δ, 1 / 2 - δ) : ℝ × ℝ).2 - ((-(1 / 2 - δ), -(1 / 2 - δ)) : ℝ × ℝ).2
            = 1 - 2 * δ := by simp; ring
        rw [e]; exact hdM)
      hn' hnh I hsub
    convert this using 3
    · unfold cnt pre sqr
      congr
    · rfl
  have hMP : sqr (1 / 2 - δ) ⊆ sqr (1 / 2 + δ) := hMC.trans hCP
  have A1 : (volume (pre w (sqr (1 / 2 - δ)))).toReal ≤ (volume (pre w C)).toReal :=
    ENNReal.toReal_mono (pre_fin' w _) (measure_mono (inter_subset_inter_right _
      (preimage_mono hMC)))
  have A2 : (volume (pre w C)).toReal ≤ (volume (pre w (sqr (1 / 2 + δ)))).toReal :=
    ENNReal.toReal_mono (pre_fin' w _) (measure_mono (inter_subset_inter_right _
      (preimage_mono hCP)))
  have hs := sandwich (sq_nonneg h) kM kP hm1 hm2 A1 A2
  -- the frame
  have hmP : MeasurableSet (sqr (1 / 2 + δ)) := measurableSet_Icc.prod measurableSet_Icc
  have hmM : MeasurableSet (sqr (1 / 2 - δ)) := measurableSet_Icc.prod measurableSet_Icc
  have hu : pre w (sqr (1 / 2 + δ))
      = pre w (sqr (1 / 2 - δ)) ∪ pre w (sqr (1 / 2 + δ) \ sqr (1 / 2 - δ)) := by
    unfold pre
    rw [← inter_union_distrib_left, ← preimage_union, union_sdiff_cancel hMP]
  have hdj : Disjoint (pre w (sqr (1 / 2 - δ))) (pre w (sqr (1 / 2 + δ) \ sqr (1 / 2 - δ))) :=
    ((disjoint_sdiff_right).preimage _).mono inter_subset_right inter_subset_right
  have e1 : (volume (pre w (sqr (1 / 2 + δ)))).toReal = (volume (pre w (sqr (1 / 2 - δ)))).toReal
      + (volume (pre w (sqr (1 / 2 + δ) \ sqr (1 / 2 - δ)))).toReal := by
    rw [hu, measure_union hdj (pre_measurable w (hmP.diff hmM)),
      ENNReal.toReal_add (pre_fin' w _) (pre_fin' w _)]
  have hfD : volume (sqr (1 / 2 + δ) \ sqr (1 / 2 - δ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (sqr_fin _) (measure_mono sdiff_subset)
  have e2 := (area_bounds hw (hmP.diff hmM) hfD ha0 (b := b) fun y hy => by
    obtain ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, hnot⟩ := hy
    have u1 : y.1 ^ 2 ≤ (1 / 2 + δ) ^ 2 := sq_le_sq' a1 a2
    have u2 : y.2 ^ 2 ≤ (1 / 2 + δ) ^ 2 := sq_le_sq' a3 a4
    refine ⟨?_, by unfold nsq; linarith⟩
    by_contra hc
    push Not at hc
    unfold nsq at hc
    have s1 : y.1 ^ 2 < a ^ 2 := by nlinarith [sq_nonneg y.2]
    have s2 : y.2 ^ 2 < a ^ 2 := by nlinarith [sq_nonneg y.1]
    have b1 := abs_lt_of_sq_lt_sq' s1 ha0.le
    have b2 := abs_lt_of_sq_lt_sq' s2 ha0.le
    exact hnot ⟨⟨b1.1.le, b1.2.le⟩, ⟨b2.1.le, b2.2.le⟩⟩).2
  rw [← pre_set] at e2
  have e3 : (volume (sqr (1 / 2 + δ) \ sqr (1 / 2 - δ))).toReal = 8 * δ := by
    rw [measure_sdiff hMP hmM.nullMeasurableSet (sqr_fin _),
      ENNReal.toReal_sub_of_le (measure_mono hMP) (sqr_fin _), sqr_volume (by linarith),
      sqr_volume (by linarith)]
    ring
  rw [e3] at e2
  linarith

end

#print axioms zero_dev
