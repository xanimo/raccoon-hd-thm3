/-
The (17h²)²/A part of a term, summed over the cells that a grid point is sent to.

`hit_point`: a grid point k sent to the widened cell of c gives
(17h²)²/A ≤ 578·w·V·h²/(k₁² + k₂²), since |pt k|² = exp(−|y|²/(2w)) ≤ 2wV·A.
`mult4`: a point lies in at most 4 widened cells. `hit_sum` sums over the cells with
`lat_sum`.
-/
import Radii
import Lat
import Rest

open Finset

noncomputable section

theorem hit_point {w h V δ : ℝ} (hw : 0 < w) (hh : 0 < h) (hδ0 : 0 < δ) (c : ℤ × ℤ)
    (ha : 0 < aa2 δ c) (hV : Real.exp ((bb2 δ c - aa2 δ c) / (2 * w)) ≤ V) {A : ℝ}
    (hA1 : Real.exp (-bb2 δ c / (2 * w)) / (2 * w) ≤ A) {k : ℤ × ℤ}
    (hk : ymap w (pt h k) ∈ cellP δ c) :
    (17 * h ^ 2) ^ 2 / A ≤ 578 * w * V * h ^ 2 * (1 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) := by
  have h2w : 0 < 2 * w := by positivity
  have hA : 0 < A := lt_of_lt_of_le (div_pos (Real.exp_pos _) h2w) hA1
  have hr := radii_true hδ0 c hk
  have hx : pt h k ∈ ymap w ⁻¹' cellP δ c := hk
  rw [pre_eq hw (fun y hy => lt_of_lt_of_le ha (radii_true hδ0 c hy).1)] at hx
  obtain ⟨x0, x1, -⟩ := hx
  have e := nsq_of_ymap hw x0 x1
  have hD : nsq (pt h k) = h ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
    unfold nsq pt
    ring
  have hDpos : 0 < (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
    rw [hD] at x0
    by_contra hn
    have : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hn) (by positivity)
    rw [this, mul_zero] at x0
    exact lt_irrefl _ x0
  have h1 : nsq (pt h k) ≤ Real.exp (-aa2 δ c / (2 * w)) := by
    rw [e]
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff_of_pos_right h2w]
    linarith [hr.1]
  have h2 : Real.exp (-aa2 δ c / (2 * w))
      = Real.exp ((bb2 δ c - aa2 δ c) / (2 * w)) * Real.exp (-bb2 δ c / (2 * w)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (-bb2 δ c / (2 * w)) ≤ 2 * w * A := (div_le_iff₀' h2w).mp hA1
  have hV0 : 0 ≤ V := (Real.exp_pos _).le.trans hV
  have h4 : h ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ V * (2 * w * A) := by
    rw [← hD]
    refine h1.trans ?_
    rw [h2]
    exact mul_le_mul hV h3 (Real.exp_pos _).le hV0
  rw [mul_one_div, div_le_div_iff₀ hA hDpos]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 289 * h ^ 2)
  nlinarith

/-- A point lies in at most 4 widened cells. -/
theorem mult4 {δ : ℝ} (hδ : δ < 1 / 4) (T : Finset (ℤ × ℤ)) (y : ℝ × ℝ) :
    (open Classical in (T.filter fun c => y ∈ cellP δ c).card) ≤ 4 := by
  classical
  have key : ∀ (t : ℝ) (j : ℤ), (j : ℝ) - 1 / 2 - δ ≤ t → t ≤ j + 1 / 2 + δ →
      j ∈ Icc ⌈t - 3 / 4⌉ (⌈t - 3 / 4⌉ + 1) := fun t j l1 l2 => by
    rw [mem_Icc]
    constructor
    · exact Int.ceil_le.mpr (by linarith)
    · have := Int.le_ceil (t - 3 / 4)
      have : ((j : ℝ)) < (⌈t - 3 / 4⌉ : ℝ) + 2 := by linarith
      have : j < ⌈t - 3 / 4⌉ + 2 := by exact_mod_cast this
      omega
  have hsub : (T.filter fun c => y ∈ cellP δ c)
      ⊆ Icc ⌈y.1 - 3 / 4⌉ (⌈y.1 - 3 / 4⌉ + 1) ×ˢ Icc ⌈y.2 - 3 / 4⌉ (⌈y.2 - 3 / 4⌉ + 1) := by
    intro c hc
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := (mem_filter.mp hc).2
    exact mem_product.mpr ⟨key _ _ a1 a2, key _ _ a3 a4⟩
  refine (card_le_card hsub).trans ?_
  rw [card_product, Int.card_Icc, Int.card_Icc]
  have e : ∀ m : ℤ, (m + 1 + 1 - m).toNat = 2 := fun m => by omega
  rw [e, e]

open Classical in
/-- The (17h²)²/A part over the cells that a grid point is sent to. -/
theorem hit_sum {w h V δ : ℝ} (hw : 0 < w) (hh : 0 < h) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hV0 : 0 ≤ V) (T : Finset (ℤ × ℤ)) (N : ℕ) (A : ℤ × ℤ → ℝ)
    (hT : ∀ c ∈ T, 0 < aa2 δ c ∧ Real.exp ((bb2 δ c - aa2 δ c) / (2 * w)) ≤ V
      ∧ Real.exp (-bb2 δ c / (2 * w)) / (2 * w) ≤ A c) :
    ∑ c ∈ T, (if cnt h (_root_.box N) (ymap w ⁻¹' cellP δ c) = 0 then 0
        else (17 * h ^ 2) ^ 2 / A c)
      ≤ 4 * (578 * w * V * h ^ 2) * (4 * Hn N + 2 * Hn N ^ 2) := by
  set F : ℤ × ℤ → ℝ := fun k => 578 * w * V * h ^ 2 * (1 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2))
    with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => by rw [hF]; positivity
  have h1 : ∀ c ∈ T,
      (if cnt h (_root_.box N) (ymap w ⁻¹' cellP δ c) = 0 then 0 else (17 * h ^ 2) ^ 2 / A c)
        ≤ ∑ k ∈ _root_.box N, if ymap w (pt h k) ∈ cellP δ c then F k else 0 := fun c hc => by
    have hnn : ∀ k ∈ _root_.box N, 0 ≤ (if ymap w (pt h k) ∈ cellP δ c then F k else 0) :=
      fun k _ => by split_ifs <;> [exact hF0 k; exact le_rfl]
    split_ifs with h0
    · exact sum_nonneg hnn
    · obtain ⟨k, hk⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨hkI, hkS⟩ := mem_filter.mp hk
      obtain ⟨t1, t2, t3⟩ := hT c hc
      have hp := hit_point hw hh hδ0 c t1 t2 t3 (k := k) hkS
      refine hp.trans ?_
      have hs := single_le_sum hnn hkI
      have hin : ymap w (pt h k) ∈ cellP δ c := hkS
      simp only [hin, ↓reduceIte] at hs
      exact hs
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  have h2 : ∀ k ∈ _root_.box N, (∑ c ∈ T, if ymap w (pt h k) ∈ cellP δ c then F k else 0)
      ≤ 4 * F k := fun k _ => by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (((T.filter fun c => ymap w (pt h k) ∈ cellP δ c).card : ℕ) : ℝ) ≤ 4 := by
      exact_mod_cast mult4 hδ T (ymap w (pt h k))
    exact mul_le_mul_of_nonneg_right this (hF0 k)
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hz : F 0 = 0 := by simp [hF]
  have h3 : ∑ k ∈ _root_.box N, F k
      = ∑ k ∈ (_root_.box N).filter (fun k : ℤ × ℤ => k ≠ 0), F k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h0 : k = 0
    · simp [h0, hz]
    · simp [h0]
  have hsub : (_root_.box N).filter (fun k : ℤ × ℤ => k ≠ 0)
      ⊆ (Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N).filter (fun k : ℤ × ℤ => k ≠ 0) := by
    intro k hk
    obtain ⟨hb, hne⟩ := mem_filter.mp hk
    simp only [_root_.box, mem_product, mem_Ico] at hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hb.1.1, hb.1.2.le⟩,
      mem_Icc.mpr ⟨hb.2.1, hb.2.2.le⟩⟩, hne⟩
  rw [h3]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hF0 k).trans ?_
  rw [hF, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (lat_sum N) (by positivity)

end

#print axioms hit_point
#print axioms mult4
#print axioms hit_sum
