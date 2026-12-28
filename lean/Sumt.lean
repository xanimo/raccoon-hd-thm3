/-
The sum of the terms of the cells c ≠ 0 of a box, for `sampler-distance.md`.

`area_sum`: the areas of the preimages of distinct cells other than 0 add up to at most π.
`sum_terms` sums `cell_term` over the cells c ≠ 0 of the box of half side M with `sum_G`,
`hit_sum` and `area_sum`.
-/
import Cellt
import Sums
import HitSum
import Disc

open MeasureTheory Set

noncomputable section

theorem cell_nsq_pos {c : ℤ × ℤ} (hc : c ≠ 0) : ∀ y ∈ cell c, 0 < nsq y := by
  intro y hy
  by_contra hn
  have h0 : nsq y = 0 := le_antisymm (not_lt.mp hn) (by unfold nsq; positivity)
  unfold nsq at h0
  have y1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  have y2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hy
  rw [y1] at a1 a2
  rw [y2] at a3 a4
  have b1 : (c.1 : ℝ) < 1 := by linarith
  have b2 : (-1 : ℝ) < c.1 := by linarith
  have b3 : (c.2 : ℝ) < 1 := by linarith
  have b4 : (-1 : ℝ) < c.2 := by linarith
  have c1 : c.1 = 0 := by
    have : c.1 < 1 := by exact_mod_cast b1
    have : -1 < c.1 := by exact_mod_cast b2
    omega
  have c2 : c.2 = 0 := by
    have : c.2 < 1 := by exact_mod_cast b3
    have : -1 < c.2 := by exact_mod_cast b4
    omega
  exact hc (Prod.ext c1 c2)

theorem area_sum {w : ℝ} (hw : 0 < w) (T : Finset (ℤ × ℤ)) (hT : ∀ c ∈ T, c ≠ 0) :
    ∑ c ∈ T, (volume (ymap w ⁻¹' cell c)).toReal ≤ Real.pi := by
  have hsub : ∀ c ∈ T, ymap w ⁻¹' cell c ⊆ {x : ℝ × ℝ | nsq x < 1} := fun c hc => by
    rw [pre_eq hw (cell_nsq_pos (hT c hc))]
    exact fun x hx => hx.2.1
  have hfin : ∀ c ∈ T, volume (ymap w ⁻¹' cell c) ≠ ⊤ := fun c hc =>
    ne_top_of_le_ne_top disc_fin (measure_mono (hsub c hc))
  rw [← ENNReal.toReal_sum hfin, ← disc_area]
  refine ENNReal.toReal_mono disc_fin ?_
  rw [← measure_biUnion_finset (fun c _ c' _ hne => (cell_disjoint hne).preimage _)
    (fun c _ => (ymap_measurable w) (cell_measurable c))]
  exact measure_mono (iUnion₂_subset hsub)

theorem aa_le_bb {δ : ℝ} (hδ0 : 0 ≤ δ) (c : ℤ × ℤ) : aa2 δ c ≤ bb2 δ c := by
  have key : ∀ x : ℝ, 0 ≤ x → max (x - (1 / 2 + δ)) 0 ^ 2 ≤ (x + (1 / 2 + δ)) ^ 2 :=
    fun x hx => pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by linarith)) 2
  unfold aa2 bb2
  exact add_le_add (key _ (abs_nonneg _)) (key _ (abs_nonneg _))

open Classical in
theorem sum_terms {h w δ V η ε nD : ℝ} (hh : 0 < h) (hw : 0 < w) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 1000) {N : ℕ} (hN : (N : ℝ) * h = 1) (M : ℕ)
    (hV : ∀ c ∈ (boxI M).filter (fun c : ℤ × ℤ => c ≠ 0),
      Real.exp ((bb2 δ c - aa2 δ c) / (2 * w)) ≤ V)
    (hV0 : 0 ≤ V) (hκ : 8 * δ * V ≤ 1 / 100)
    (hε : |ε| < 1) (hD : nD * h ^ 2 = Real.pi * (1 + ε)) (hη : 0 < η) (m : ℤ × ℤ → ℕ)
    (hm : ∀ c ∈ (boxI M).filter (fun c : ℤ × ℤ => c ≠ 0),
      cnt h (box N) (ymap w ⁻¹' cellM δ c) ≤ m c
        ∧ m c ≤ cnt h (box N) (ymap w ⁻¹' cellP δ c)) :
    ∑ c ∈ (boxI M).filter (fun c : ℤ × ℤ => c ≠ 0),
        ((m c : ℝ) / nD - (volume (ymap w ⁻¹' cell c)).toReal / Real.pi) ^ 2
          / ((volume (ymap w ⁻¹' cell c)).toReal / Real.pi)
      ≤ 2 / (Real.pi * (1 - |ε|) ^ 2)
        * ((1 + η) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * V))
              * ((1 + 1811 / 100) ^ 2 * (804 / 100) * (4 * Hn M + 2 * Hn M ^ 2)
                + (2 * M + 1) ^ 2 * ((1 + 1811 / 100) * (1811 / 100) / w
                  + 1811 / 100 * (M + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)))
            + 2 * (1 + 1 / η)
              * (4 * (578 * w * V * h ^ 2) * (4 * Hn N + 2 * Hn N ^ 2)
                + 64 * δ ^ 2 * V ^ 2 * Real.pi)
            + ε ^ 2 * Real.pi)
        + 1 / Real.pi * (57 * h ^ 2 / w) * ((2 * M + 1) ^ 2 * (2 * (M + (1 / 2 + δ)) ^ 2)) := by
  set T := (boxI M).filter (fun c : ℤ × ℤ => c ≠ 0) with hT
  have hδ4 : δ < 1 / 4 := by linarith
  have hfacts : ∀ c ∈ T, 0 < aa2 δ c ∧ bb2 δ c ≤ 2 * (M + (1 / 2 + δ)) ^ 2 := fun c hc => by
    obtain ⟨f1, -, f3, -, -⟩ :=
      cell_facts hδ0.le hδ (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2
    exact ⟨f1, f3⟩
  set A : ℤ × ℤ → ℝ := fun c => (volume (ymap w ⁻¹' cell c)).toReal with hA
  set G : ℤ × ℤ → ℝ := fun c => (1 + bb2 δ c / (2 * w) + bb2 δ c / aa2 δ c) ^ 2 / aa2 δ c
    with hG
  set B : ℤ × ℤ → ℝ := fun c =>
    if cnt h (box N) (ymap w ⁻¹' cellP δ c) = 0 then 0 else (17 * h ^ 2) ^ 2 / A c with hB
  set c0 := 2 / (Real.pi * (1 - |ε|) ^ 2) with hc0
  have hpi := Real.pi_pos
  have hc00 : 0 ≤ c0 := by
    have : 0 < 1 - |ε| := by linarith
    rw [hc0]; positivity
  -- one cell
  have h1 : ∀ c ∈ T, ((m c : ℝ) / nD - A c / Real.pi) ^ 2 / (A c / Real.pi)
      ≤ c0 * ((1 + η) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * V))) * G c
        + c0 * (2 * (1 + 1 / η)) * B c
        + c0 * (2 * (1 + 1 / η) * (64 * δ ^ 2 * V ^ 2) + ε ^ 2) * A c
        + 1 / Real.pi * (57 * h ^ 2 / w) * aa2 δ c := fun c hc => by
    have := cell_term hh hw hδ0 hδ4 hN c (hfacts c hc).1 (hV c hc) hκ hε hD hη
      (hm c hc).1 (hm c hc).2
    refine this.trans (le_of_eq ?_)
    simp only [hA, hG, hB, hc0]
    ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  -- the four sums
  have sG := sum_G M hw hδ0.le hδ
  rw [← hT] at sG
  have sA : ∑ c ∈ T, A c ≤ Real.pi :=
    area_sum hw T fun c hc => (Finset.mem_filter.mp hc).2
  have sB : ∑ c ∈ T, B c ≤ 4 * (578 * w * V * h ^ 2) * (4 * Hn N + 2 * Hn N ^ 2) := by
    refine hit_sum hw hh hδ0 hδ4 hV0 T N A fun c hc => ⟨(hfacts c hc).1, hV c hc, ?_⟩
    have ha := (hfacts c hc).1
    have hbb : 0 ≤ bb2 δ c := by unfold bb2; positivity
    have hR : ∀ y ∈ cellP δ c,
        Real.sqrt (aa2 δ c) ^ 2 ≤ nsq y ∧ nsq y ≤ Real.sqrt (bb2 δ c) ^ 2 := fun y hy => by
      rw [Real.sq_sqrt ha.le, Real.sq_sqrt hbb]
      exact radii_true hδ0 c hy
    have := (cell_area hw hδ0 c (Real.sqrt_pos.mpr ha) hR).1
    rwa [Real.sq_sqrt hbb] at this
  have sa : ∑ c ∈ T, aa2 δ c ≤ (2 * M + 1) ^ 2 * (2 * (M + (1 / 2 + δ)) ^ 2) := by
    have hcard : ((T.card : ℕ) : ℝ) ≤ (2 * M + 1) ^ 2 := by
      rw [← boxI_card]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc ∑ c ∈ T, aa2 δ c ≤ ∑ _c ∈ T, 2 * ((M : ℝ) + (1 / 2 + δ)) ^ 2 :=
          Finset.sum_le_sum fun c hc => (aa_le_bb hδ0.le c).trans (hfacts c hc).2
      _ = T.card * (2 * ((M : ℝ) + (1 / 2 + δ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * M + 1) ^ 2 * (2 * (M + (1 / 2 + δ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have k1 : 0 ≤ c0 * ((1 + η) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * V))) := by positivity
  have k2 : 0 ≤ c0 * (2 * (1 + 1 / η)) := by positivity
  have k3 : 0 ≤ c0 * (2 * (1 + 1 / η) * (64 * δ ^ 2 * V ^ 2) + ε ^ 2) := by positivity
  have k4 : 0 ≤ 1 / Real.pi * (57 * h ^ 2 / w) := by positivity
  have m1 := mul_le_mul_of_nonneg_left sG k1
  have m2 := mul_le_mul_of_nonneg_left sB k2
  have m3 := mul_le_mul_of_nonneg_left sA k3
  have m4 := mul_le_mul_of_nonneg_left sa k4
  refine (add_le_add (add_le_add (add_le_add m1 m2) m3) m4).trans (le_of_eq ?_)
  ring

end

#print axioms area_sum
#print axioms sum_terms
