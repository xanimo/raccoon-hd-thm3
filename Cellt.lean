/-
The term of one cell c ≠ 0 from the grid, for `sampler-distance.md`.

`cell_term` joins `cell_gap`, `cell_area` and `radii_true` with `cell_term_hit` and
`cell_term_unhit`: for a count m between the counts of the preimages of the narrowed and the
widened cell, the term is at most the hit bound, with (17h²)²/A counted only when a grid point
is sent to the widened cell, plus 57·h²·a²/(π·w).
-/
import Gap
import Radii
import Term2

open MeasureTheory Set

noncomputable section

open Classical in
theorem cell_term {h w δ V η ε nD : ℝ} (hh : 0 < h) (hw : 0 < w) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    {N : ℕ} (hN : (N : ℝ) * h = 1) (c : ℤ × ℤ) (ha : 0 < aa2 δ c)
    (hV : Real.exp ((bb2 δ c - aa2 δ c) / (2 * w)) ≤ V) (hκ : 8 * δ * V ≤ 1 / 100)
    (hε : |ε| < 1) (hD : nD * h ^ 2 = Real.pi * (1 + ε)) (hη : 0 < η) {m : ℕ}
    (hm1 : cnt h (box N) (ymap w ⁻¹' cellM δ c) ≤ m)
    (hm2 : m ≤ cnt h (box N) (ymap w ⁻¹' cellP δ c)) :
    ((m : ℝ) / nD - (volume (ymap w ⁻¹' cell c)).toReal / Real.pi) ^ 2
        / ((volume (ymap w ⁻¹' cell c)).toReal / Real.pi)
      ≤ 2 / (Real.pi * (1 - |ε|) ^ 2)
        * ((1 + η) * ((16 * (1 + 2 * δ) * h) ^ 2
              * (2 * w * V * ((1 + bb2 δ c / (2 * w) + bb2 δ c / aa2 δ c) ^ 2 / aa2 δ c)))
            + 2 * (1 + 1 / η)
              * ((if cnt h (box N) (ymap w ⁻¹' cellP δ c) = 0 then 0
                    else (17 * h ^ 2) ^ 2 / (volume (ymap w ⁻¹' cell c)).toReal)
                + 64 * δ ^ 2 * V ^ 2 * (volume (ymap w ⁻¹' cell c)).toReal)
            + ε ^ 2 * (volume (ymap w ⁻¹' cell c)).toReal)
        + 1 / Real.pi * (57 * h ^ 2 * aa2 δ c / w) := by
  set A := (volume (ymap w ⁻¹' cell c)).toReal with hA
  have hbb : 0 ≤ bb2 δ c := by unfold bb2; positivity
  have ha2 : Real.sqrt (aa2 δ c) ^ 2 = aa2 δ c := Real.sq_sqrt ha.le
  have hb2 : Real.sqrt (bb2 δ c) ^ 2 = bb2 δ c := Real.sq_sqrt hbb
  have hapos : 0 < Real.sqrt (aa2 δ c) := Real.sqrt_pos.mpr ha
  have hR : ∀ y ∈ cellP δ c,
      Real.sqrt (aa2 δ c) ^ 2 ≤ nsq y ∧ nsq y ≤ Real.sqrt (bb2 δ c) ^ 2 := fun y hy => by
    rw [ha2, hb2]
    exact radii_true hδ0 c hy
  have hsub : ymap w ⁻¹' cellP δ c ⊆ ⋃ k ∈ box N, gsq h k := by
    rw [pre_eq hw (fun y hy => lt_of_lt_of_le ha (radii_true hδ0 c hy).1)]
    exact fun x hx => disc_cover hh hN hx.2.1
  have hm1' : (cnt h (box N) (ymap w ⁻¹' cellM δ c) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm2' : (m : ℝ) ≤ cnt h (box N) (ymap w ⁻¹' cellP δ c) := by exact_mod_cast hm2
  have gap := cell_gap hh hw hδ0 hδ c hapos (Real.sqrt_nonneg _) hR (box N) hsub hm1' hm2'
  obtain ⟨ar1, ar2⟩ := cell_area hw hδ0 c hapos hR
  rw [← hA] at gap ar1 ar2
  rw [ha2, hb2] at gap
  rw [hb2] at ar1
  rw [ha2] at ar2
  have hV' : Real.exp ((Real.sqrt (bb2 δ c) ^ 2 - Real.sqrt (aa2 δ c) ^ 2) / (2 * w)) ≤ V := by
    rw [ha2, hb2]; exact hV
  have hV0 : 0 ≤ V := (Real.exp_pos _).le.trans hV
  have hApos : 0 < A := lt_of_lt_of_le (div_pos (Real.exp_pos _) (by positivity)) ar1
  have hpi := Real.pi_pos
  have h1e : 0 < 1 - |ε| := by linarith
  have hc0 : 2 / Real.pi ≤ 2 / (Real.pi * (1 - |ε|) ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (1 - |ε|) ^ 2 ≤ 1 := by nlinarith [abs_nonneg ε]
    nlinarith
  have hc00 : 0 ≤ 2 / (Real.pi * (1 - |ε|) ^ 2) := by positivity
  set L := (16 * (1 + 2 * δ) * h) ^ 2
    * (2 * w * V * ((1 + bb2 δ c / (2 * w) + bb2 δ c / aa2 δ c) ^ 2 / aa2 δ c)) with hL
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hδ00 : 0 ≤ δ := hδ0.le
  have hη1 : 0 ≤ 2 * (1 + 1 / η) := by positivity
  by_cases h0 : cnt h (box N) (ymap w ⁻¹' cellP δ c) = 0
  · have hm0 : m = 0 := by omega
    simp only [h0, ↓reduceIte, zero_add]
    subst hm0
    simp only [Nat.cast_zero] at gap ⊢
    have un := cell_term_unhit (nD := nD) (h := h) (A := A) (w := w)
      (a := Real.sqrt (aa2 δ c)) (b := Real.sqrt (bb2 δ c)) (V := V) (δ := δ)
      hw hapos hh hδ00 hApos (by rw [hb2]; exact ar1) (by rw [ha2]; exact ar2) hV' hκ
      (by rw [ha2, hb2]; exact gap)
    rw [ha2, hb2, ← hL] at un
    refine un.trans ?_
    have t1 : 1 / Real.pi * (13 / 10 * L) ≤ 2 / (Real.pi * (1 - |ε|) ^ 2) * ((1 + η) * L) := by
      have e1 : 1 / Real.pi * (13 / 10 * L) ≤ 2 / Real.pi * L := by
        have : 0 ≤ L / Real.pi := by positivity
        have e : 1 / Real.pi * (13 / 10 * L) = 13 / 10 * (L / Real.pi) := by ring
        have e' : 2 / Real.pi * L = 2 * (L / Real.pi) := by ring
        rw [e, e']
        linarith
      have e2 : 2 / Real.pi * L ≤ 2 / (Real.pi * (1 - |ε|) ^ 2) * L :=
        mul_le_mul_of_nonneg_right hc0 hL0
      have e3 : 2 / (Real.pi * (1 - |ε|) ^ 2) * L
          ≤ 2 / (Real.pi * (1 - |ε|) ^ 2) * ((1 + η) * L) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hc00
      linarith
    have t2 : 0 ≤ 2 / (Real.pi * (1 - |ε|) ^ 2)
        * (2 * (1 + 1 / η) * (64 * δ ^ 2 * V ^ 2 * A) + ε ^ 2 * A) := by positivity
    have e : 1 / Real.pi * (13 / 10 * L + 57 * h ^ 2 * aa2 δ c / w)
        = 1 / Real.pi * (13 / 10 * L) + 1 / Real.pi * (57 * h ^ 2 * aa2 δ c / w) := by ring
    rw [e]
    linarith
  · simp only [h0, ↓reduceIte]
    have hi := cell_term_hit (n := (m : ℝ)) (nD := nD) (h := h) (A := A) (ε := ε) (η := η)
      (w := w) (a := Real.sqrt (aa2 δ c)) (b := Real.sqrt (bb2 δ c)) (V := V) (δ := δ)
      (Bβ := (17 * h ^ 2) ^ 2 / A) hw hapos hh hδ00 hApos hε hD hη
      (by rw [hb2]; exact ar1) hV' le_rfl (by rw [ha2, hb2]; exact gap)
    rw [ha2, hb2, ← hL] at hi
    refine hi.trans (le_add_of_nonneg_right ?_)
    positivity

end

#print axioms cell_term
