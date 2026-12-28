/-
The count and the area of one cell in closed form, for `sampler-distance.md`.

`cell_gap`: `cell_dev` with ⌈Λ·(1 + 2δ)/h⌉ pieces a side, which gives
|m·h² − A| ≤ 16(1 + 2δ)·Λ·h + 17h² + 8δ·exp(−a²/(2w))/(2w). `cell_area`: A lies between
exp(−b²/(2w))/(2w) and (1 + 2δ)²·exp(−a²/(2w))/(2w).
-/
import Samp

open MeasureTheory Set

noncomputable section

theorem cell_volume (c : ℤ × ℤ) : volume (cell c) = 1 := by
  unfold cell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have e1 : (c.1 : ℝ) + 1 / 2 - (c.1 - 1 / 2) = 1 := by ring
  have e2 : (c.2 : ℝ) + 1 / 2 - (c.2 - 1 / 2) = 1 := by ring
  rw [e1, e2]
  simp

open Classical in
theorem cell_gap {h w : ℝ} (hh : 0 < h) (hw : 0 < w) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (c : ℤ × ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hR : ∀ y ∈ cellP δ c, a ^ 2 ≤ nsq y ∧ nsq y ≤ b ^ 2)
    (I : Finset (ℤ × ℤ)) (hsub : ymap w ⁻¹' cellP δ c ⊆ ⋃ k ∈ I, gsq h k) {m : ℝ}
    (hm1 : (cnt h I (ymap w ⁻¹' cellM δ c) : ℝ) ≤ m)
    (hm2 : m ≤ cnt h I (ymap w ⁻¹' cellP δ c)) :
    |m * h ^ 2 - (volume (ymap w ⁻¹' cell c)).toReal|
      ≤ 16 * (1 + 2 * δ) * (phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2)) * h
        + 17 * h ^ 2 + Real.exp (-a ^ 2 / (2 * w)) / (2 * w) * (8 * δ) := by
  set Λ := phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) with hΛ
  have hΛ0 : 0 < Λ := mul_pos (phi_pos w (by positivity)) (by positivity)
  have hx : 0 < Λ * (1 + 2 * δ) / h := by positivity
  set n := ⌈Λ * (1 + 2 * δ) / h⌉₊ with hn
  have hn0 : 0 < n := Nat.ceil_pos.mpr hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hle : Λ * (1 + 2 * δ) / h ≤ n := Nat.le_ceil _
  have hlt : (n : ℝ) < Λ * (1 + 2 * δ) / h + 1 := Nat.ceil_lt_add_one hx.le
  have hd : Λ * ((1 + 2 * δ) / n) ≤ h := by
    rw [div_le_iff₀ hh] at hle
    rw [← mul_div_assoc, div_le_iff₀ hn']
    linarith
  have key := cell_dev hh hw hδ0 hδ c ha hb hR hn0 hd I hsub hm1 hm2
  have e : h ^ 2 * (Λ * (1 + 2 * δ) / h + 1) = Λ * (1 + 2 * δ) * h + h ^ 2 := by
    field_simp
  have : h ^ 2 * (n : ℝ) ≤ Λ * (1 + 2 * δ) * h + h ^ 2 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left hlt.le (sq_nonneg h)
  linarith

theorem cell_area {w : ℝ} (hw : 0 < w) {δ : ℝ} (hδ0 : 0 < δ) (c : ℤ × ℤ) {a b : ℝ}
    (ha : 0 < a) (hR : ∀ y ∈ cellP δ c, a ^ 2 ≤ nsq y ∧ nsq y ≤ b ^ 2) :
    Real.exp (-b ^ 2 / (2 * w)) / (2 * w) ≤ (volume (ymap w ⁻¹' cell c)).toReal ∧
      (volume (ymap w ⁻¹' cell c)).toReal
        ≤ Real.exp (-a ^ 2 / (2 * w)) / (2 * w) * (1 + 2 * δ) ^ 2 := by
  have hcP := cell_sub_cellP hδ0 c
  have hposP : ∀ y ∈ cellP δ c, 0 < nsq y := fun y hy =>
    lt_of_lt_of_le (by positivity) (hR y hy).1
  have hpos : ∀ y ∈ cell c, 0 < nsq y := fun y hy => hposP y (hcP hy)
  have hfin : volume (cell c) ≠ ⊤ := by rw [cell_volume]; simp
  have hfinP : volume (cellP δ c) ≠ ⊤ := by
    rw [cellP_volume hδ0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  constructor
  · have := (area_bounds hw (cell_measurable c) hfin ha fun y hy => hR y (hcP hy)).1
    rw [← pre_eq hw hpos, cell_volume] at this
    simpa using this
  · have h1 := (area_bounds hw (cellP_measurable δ c) hfinP ha hR).2
    rw [← pre_eq hw hposP, cellP_volume hδ0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith)] at h1
    have h2 : (volume (ymap w ⁻¹' cell c)).toReal ≤ (volume (ymap w ⁻¹' cellP δ c)).toReal :=
      ENNReal.toReal_mono (pre_fin hw (cellP_measurable δ c) hfinP hposP)
        (measure_mono (preimage_mono hcP))
    have e : (1 + 2 * δ) * (1 + 2 * δ) = (1 + 2 * δ) ^ 2 := by ring
    rw [e] at h1
    exact h2.trans h1

end

#print axioms cell_gap
#print axioms cell_area
