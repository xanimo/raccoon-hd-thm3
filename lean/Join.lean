/-
The sum Σ P²/Q for the sampler's counts, for `sampler-distance.md`.

P c is the number of grid points of the punctured disc that the sampler sends to c over their
number, Q c is the area of the preimage of the cell of c over π, and T is the box of half side
M. `pair_facts` gives Σ P = 1, Q > 0 and Σ Q ≤ 1. `pair_join` bounds Σ P²/Q by 1 plus the
bound of `sum_terms`, the term of the cell 0 and the mass outside the box.
-/
import Sumt
import Pair
import Outs

open MeasureTheory Set

noncomputable section

open Classical in
/-- The number of grid points of the punctured disc. -/
def nDisc (h : ℝ) (N : ℕ) : ℕ :=
  ((box N).filter fun k => 0 < nsq (pt h k) ∧ nsq (pt h k) < 1).card

theorem pre_cell_eq {w : ℝ} (hw : 0 < w) {c : ℤ × ℤ} (hc : c ≠ 0) :
    pre w (cell c) = ymap w ⁻¹' cell c := by
  rw [pre_set, pre_eq hw (cell_nsq_pos hc)]

theorem pre_sub_disc (w : ℝ) (S : Set (ℝ × ℝ)) : pre w S ⊆ {x : ℝ × ℝ | nsq x < 1} :=
  fun _ hx => hx.1.2

theorem pre_le_pi (w : ℝ) (S : Set (ℝ × ℝ)) : (volume (pre w S)).toReal ≤ Real.pi := by
  rw [← disc_area]
  exact ENNReal.toReal_mono disc_fin (measure_mono (pre_sub_disc w S))

theorem pre_sum_le (w : ℝ) (T : Finset (ℤ × ℤ)) :
    ∑ c ∈ T, (volume (pre w (cell c))).toReal ≤ Real.pi := by
  rw [← ENNReal.toReal_sum fun c _ => pre_fin' w _, ← disc_area]
  refine ENNReal.toReal_mono disc_fin ?_
  have e := measure_biUnion_finset (μ := volume) (s := T) (f := fun c => pre w (cell c))
    (fun c _ c' _ hne => ((cell_disjoint hne).preimage _).mono inter_subset_right
      inter_subset_right)
    (fun c _ => pre_measurable w (cell_measurable c))
  rw [← e]
  exact measure_mono (iUnion₂_subset fun c _ => pre_sub_disc w _)

theorem pre_cell_pos {w δ : ℝ} (hw : 0 < w) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000) {M : ℕ}
    {c : ℤ × ℤ} (hc : c ∈ boxI M) : 0 < (volume (pre w (cell c))).toReal := by
  by_cases h0 : c = 0
  · rw [h0]
    exact lt_of_lt_of_le (by positivity) (zero_area hw)
  · rw [pre_cell_eq hw h0]
    obtain ⟨f1, -, -, -, -⟩ := cell_facts hδ0.le hδ hc h0
    have hbb : 0 ≤ bb2 δ c := by unfold bb2; positivity
    have hR : ∀ y ∈ cellP δ c,
        Real.sqrt (aa2 δ c) ^ 2 ≤ nsq y ∧ nsq y ≤ Real.sqrt (bb2 δ c) ^ 2 := fun y hy => by
      rw [Real.sq_sqrt f1.le, Real.sq_sqrt hbb]
      exact radii_true hδ0 c hy
    exact lt_of_lt_of_le (by positivity) (cell_area hw hδ0 c (Real.sqrt_pos.mpr f1) hR).1

/-- Outside the cells of the box the density is at most exp(−(M + 1/2)²/(2w)). -/
theorem out_box {w : ℝ} (hw : 0 < w) (M : ℕ) {y : ℝ × ℝ} (hy : ∀ c ∈ boxI M, y ∉ cell c) :
    Real.exp (-nsq y / (2 * w)) ≤ Real.exp (-((M : ℝ) + 1 / 2) ^ 2 / (2 * w)) := by
  obtain ⟨c, hc⟩ := cell_of y
  have hnot : c ∉ boxI M := fun hin => hy c hin hc
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hc
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have key : ∀ (j : ℤ) (t : ℝ), (j : ℝ) - 1 / 2 ≤ t → t < j + 1 / 2 →
      j ∉ Finset.Icc (-(M : ℤ)) M → ((M : ℝ) + 1 / 2) ^ 2 ≤ t ^ 2 := fun j t l1 l2 hj => by
    rw [Finset.mem_Icc, not_and_or] at hj
    rcases hj with hj | hj
    · have : j ≤ -(M : ℤ) - 1 := by omega
      have : (j : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast this
      nlinarith
    · have : (M : ℤ) + 1 ≤ j := by omega
      have : (M : ℝ) + 1 ≤ j := by exact_mod_cast this
      nlinarith
  have hn : ((M : ℝ) + 1 / 2) ^ 2 ≤ nsq y := by
    unfold nsq
    by_cases h1 : c.1 ∈ Finset.Icc (-(M : ℤ)) M
    · have h2 : c.2 ∉ Finset.Icc (-(M : ℤ)) M := fun h2 =>
        hnot (Finset.mem_product.mpr ⟨h1, h2⟩)
      nlinarith [key _ _ a3 a4 h2, sq_nonneg y.1]
    · nlinarith [key _ _ a1 a2 h1, sq_nonneg y.2]
  refine Real.exp_le_exp.mpr ?_
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith

section

variable {h w δ : ℝ} {N M : ℕ} {out : ℤ × ℤ → ℤ × ℤ}

theorem pair_facts (hh : 0 < h) (hw : 0 < w) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (hN : (N : ℝ) * h = 1) (hM1 : 1 ≤ M) (hM : 4 * w * Real.log N ≤ ((M : ℝ) - 1) ^ 2)
    (hhi : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k))
    (hnD : 0 < nDisc h N) :
    (∑ c ∈ boxI M, (ncnt h N out c : ℝ) / nDisc h N = 1) ∧
      (∀ c ∈ boxI M, 0 < (volume (pre w (cell c))).toReal / Real.pi) ∧
      ∑ c ∈ boxI M, (volume (pre w (cell c))).toReal / Real.pi ≤ 1 := by
  have hpi := Real.pi_pos
  have hnD' : (0 : ℝ) < nDisc h N := by exact_mod_cast hnD
  refine ⟨?_, fun c hc => div_pos (pre_cell_pos hw hδ0 hδ hc) hpi, ?_⟩
  · have hs := ncnt_sum h N out (boxI M) fun k hk h0 h1 =>
      out_in_box hh hw hδ0 hδ hN hM1 hM h0 h1 (hhi k hk h0 h1)
    rw [← Finset.sum_div, div_eq_one_iff_eq hnD'.ne']
    have : ((∑ c ∈ boxI M, ncnt h N out c : ℕ) : ℝ) = (nDisc h N : ℝ) := by
      rw [hs]; rfl
    rw [← this]
    push_cast
    rfl
  · rw [← Finset.sum_div, div_le_one hpi]
    exact pre_sum_le w _

open Classical in
theorem pair_join {V η ε ρ : ℝ} (hh : 0 < h) (hw : 0 < w) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (hN : (N : ℝ) * h = 1) (hM1 : 1 ≤ M) (hM : 4 * w * Real.log N ≤ ((M : ℝ) - 1) ^ 2)
    (hV : ∀ c ∈ (boxI M).filter (fun c : ℤ × ℤ => c ≠ 0),
      Real.exp ((bb2 δ c - aa2 δ c) / (2 * w)) ≤ V)
    (hV0 : 0 ≤ V) (hκ : 8 * δ * V ≤ 1 / 100) (hη : 0 < η)
    (hlo : ∀ c, ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellM δ c → out k = c)
    (hhi : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k))
    (hε : |ε| < 1) (hD : (nDisc h N : ℝ) * h ^ 2 = Real.pi * (1 + ε))
    (hρ : 0 ≤ ρ) (hρ2 : Real.exp (-((M : ℝ) + 1 / 2) ^ 2 / (2 * w)) ≤ ρ ^ 2)
    {n0 : ℕ} (hn0 : 0 < n0)
    (hd0 : phi w ((1 / 2 - δ) ^ 2)
      * (1 + (1 + 2 * δ) ^ 2 / (2 * w) + (1 + 2 * δ) ^ 2 / (1 / 2 - δ) ^ 2)
      * ((1 + 2 * δ) / n0) ≤ h)
    {n' : ℕ} (hn' : 0 < n') (hnh : (1 - -1 : ℝ) / n' ≤ h) :
    ∑ c ∈ boxI M, ((ncnt h N out c : ℝ) / nDisc h N) ^ 2
        / ((volume (pre w (cell c))).toReal / Real.pi)
      ≤ 1
        + ((2 / (Real.pi * (1 - |ε|) ^ 2)
            * ((h ^ 2 * (16 * n0 + 16 * n' + 1)
                  + Real.exp (-(1 / 2 - δ) ^ 2 / (2 * w)) / (2 * w) * (8 * δ)) ^ 2
                * (16 * w * Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w))) + ε ^ 2 * Real.pi))
          + (2 / (Real.pi * (1 - |ε|) ^ 2)
            * ((1 + η) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * V))
                  * ((1 + 1811 / 100) ^ 2 * (804 / 100) * (4 * Hn M + 2 * Hn M ^ 2)
                    + (2 * M + 1) ^ 2 * ((1 + 1811 / 100) * (1811 / 100) / w
                      + 1811 / 100 * (M + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)))
                + 2 * (1 + 1 / η)
                  * (4 * (578 * w * V * h ^ 2) * (4 * Hn N + 2 * Hn N ^ 2)
                    + 64 * δ ^ 2 * V ^ 2 * Real.pi)
                + ε ^ 2 * Real.pi)
            + 1 / Real.pi * (57 * h ^ 2 / w)
              * ((2 * M + 1) ^ 2 * (2 * (M + (1 / 2 + δ)) ^ 2))))
        + 4 * ρ ^ 2 / Real.pi := by
  have hpi := Real.pi_pos
  have hδ4 : δ < 1 / 4 := by linarith
  have hnDpos : (0 : ℝ) < nDisc h N := by
    have h1 : 0 < 1 + ε := by have := neg_abs_le ε; linarith
    have : 0 < (nDisc h N : ℝ) * h ^ 2 := by rw [hD]; positivity
    by_contra hn
    have h0 : (nDisc h N : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg _)
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  have hnD : 0 < nDisc h N := by exact_mod_cast hnDpos
  obtain ⟨hP1, hQ, -⟩ := pair_facts (out := out) hh hw hδ0 hδ hN hM1 hM hhi hnD
  have hr : 1 - ∑ c ∈ boxI M, (volume (pre w (cell c))).toReal / Real.pi
      ≤ 4 * ρ ^ 2 / Real.pi := by
    have := rest_small hw (boxI M) hρ fun y hy => (out_box hw M hy).trans hρ2
    rw [← Finset.sum_div, le_div_iff₀ hpi]
    have e : (1 - (∑ c ∈ boxI M, (volume (pre w (cell c))).toReal) / Real.pi) * Real.pi
        = Real.pi - ∑ c ∈ boxI M, (volume (pre w (cell c))).toReal := by
      field_simp
    rw [e]
    exact this
  refine (chi_split (boxI M) _ _ hQ hP1 hr).trans ?_
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  have h0T : (0 : ℤ × ℤ) ∈ boxI M := by
    simp [boxI]
  rw [← Finset.add_sum_erase _ _ h0T, ← Finset.filter_ne']
  refine add_le_add ?_ ?_
  · -- the cell 0
    obtain ⟨z1, z2⟩ := zero_between (w := w) (hlo 0) hhi
    have z1' : (cnt h (box N) (pre w (sqr (1 / 2 - δ))) : ℝ) ≤ (ncnt h N out 0 : ℝ) := by
      exact_mod_cast z1
    have z2' : (ncnt h N out 0 : ℝ) ≤ cnt h (box N) (pre w (sqr (1 / 2 + δ))) := by
      exact_mod_cast z2
    have dev := zero_dev hh hw hδ0 hδ4 (C := cell 0)
      (by rw [← cellM_zero]; exact cellM_sub_cell hδ0 0)
      (by rw [← cellP_zero]; exact cell_sub_cellP hδ0 0)
      hn0 hd0 hn' hnh (box N) (disc_cover hh hN) z1' z2'
    have zt := zero_term hw hε hD (zero_area hw) dev
    refine zt.trans ?_
    have h1e : 0 < 1 - |ε| := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left (pre_le_pi w (cell 0)) (sq_nonneg ε)
    linarith
  · -- the other cells
    have st := sum_terms hh hw hδ0 hδ hN M hV hV0 hκ hε hD hη (ncnt h N out) fun c hc => by
      obtain ⟨hcT, hc0⟩ := Finset.mem_filter.mp hc
      obtain ⟨f1, -, -, -, -⟩ := cell_facts hδ0.le hδ hcT hc0
      exact ncnt_between hw (fun y hy => lt_of_lt_of_le f1 (radii_true hδ0 c hy).1)
        ((cellM_sub_cell hδ0 c).trans (cell_sub_cellP hδ0 c)) (hlo c) hhi
    refine le_trans (le_of_eq ?_) st
    refine Finset.sum_congr ?_ fun c hc => ?_
    · ext c; simp
    · rw [pre_cell_eq hw (Finset.mem_filter.mp hc).2]

end

end

#print axioms pair_facts
#print axioms pair_join
