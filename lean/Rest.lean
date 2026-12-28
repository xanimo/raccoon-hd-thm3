/-
The mass outside a finite set of cells, r of `sampler-distance.md`.

`pre w S` is the part of the punctured unit disc that ymap sends into S. `cell_of` and
`cell_disjoint`: the cells partition the plane. `nsq_of_ymap`: |x|² = exp(−|ymap x|²/(2w)) on
the punctured disc. `rest_small`: if every y outside the cells of T has
exp(−|y|²/(2w)) ≤ ρ², then π minus the areas of the preimages of the cells of T is at most
4ρ².
-/
import Samp
import Disc

open MeasureTheory Set

noncomputable section

def pre (w : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := nsq ⁻¹' Ioo 0 1 ∩ ymap w ⁻¹' S

theorem pre_measurable (w : ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (pre w S) :=
  (nsq_continuous.measurable measurableSet_Ioo).inter ((ymap_measurable w) hS)

theorem cell_of (y : ℝ × ℝ) : ∃ c : ℤ × ℤ, y ∈ cell c := by
  refine ⟨(⌊y.1 + 1 / 2⌋, ⌊y.2 + 1 / 2⌋), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := Int.floor_le (y.1 + 1 / 2)
    simp only
    linarith
  · have := Int.lt_floor_add_one (y.1 + 1 / 2)
    simp only
    linarith
  · have := Int.floor_le (y.2 + 1 / 2)
    simp only
    linarith
  · have := Int.lt_floor_add_one (y.2 + 1 / 2)
    simp only
    linarith

theorem cell_disjoint {c c' : ℤ × ℤ} (h : c ≠ c') : Disjoint (cell c) (cell c') := by
  rw [Set.disjoint_left]
  rintro y ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  have one : ∀ i j : ℤ, (i : ℝ) - 1 / 2 < (j : ℝ) + 1 / 2 → i ≤ j := fun i j hij => by
    have : (i : ℝ) < j + 1 := by linarith
    have : i < j + 1 := by exact_mod_cast this
    omega
  refine h (Prod.ext ?_ ?_)
  · exact le_antisymm (one _ _ (by linarith)) (one _ _ (by linarith))
  · exact le_antisymm (one _ _ (by linarith)) (one _ _ (by linarith))

theorem nsq_of_ymap {w : ℝ} (hw : 0 < w) {x : ℝ × ℝ} (h0 : 0 < nsq x) (h1 : nsq x < 1) :
    nsq x = Real.exp (-nsq (ymap w x) / (2 * w)) := by
  rw [nsq_ymap hw h0 h1]
  have : -(2 * w * -Real.log (nsq x)) / (2 * w) = Real.log (nsq x) := by
    field_simp
  rw [this, Real.exp_log h0]

theorem disc_fin : volume {x : ℝ × ℝ | nsq x < 1} ≠ ⊤ := by
  intro hc
  have := disc_area
  rw [hc] at this
  simp at this
  exact Real.pi_pos.ne' this.symm

theorem pre_fin' (w : ℝ) (S : Set (ℝ × ℝ)) : volume (pre w S) ≠ ⊤ :=
  ne_top_of_le_ne_top disc_fin (measure_mono fun x hx => hx.1.2)

/-- The mass outside the cells of T. -/
theorem rest_small {w : ℝ} (hw : 0 < w) (T : Finset (ℤ × ℤ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hout : ∀ y : ℝ × ℝ, (∀ c ∈ T, y ∉ cell c) → Real.exp (-nsq y / (2 * w)) ≤ ρ ^ 2) :
    Real.pi - ∑ c ∈ T, (volume (pre w (cell c))).toReal ≤ 4 * ρ ^ 2 := by
  have hcov : {x : ℝ × ℝ | nsq x < 1}
      ⊆ ((⋃ c ∈ T, pre w (cell c)) ∪ Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) ∪ {0} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    left
    have h0 := nsq_pos_of_ne hx0
    have h1 : nsq x < 1 := hx
    by_cases hc : ∃ c ∈ T, ymap w x ∈ cell c
    · obtain ⟨c, hcT, hy⟩ := hc
      left
      simp only [mem_iUnion, exists_prop]
      exact ⟨c, hcT, ⟨h0, h1⟩, hy⟩
    · right
      push Not at hc
      have hle := hout (ymap w x) hc
      rw [← nsq_of_ymap hw h0 h1] at hle
      have s1 : x.1 ^ 2 ≤ ρ ^ 2 := by unfold nsq at hle; nlinarith [sq_nonneg x.2]
      have s2 : x.2 ^ 2 ≤ ρ ^ 2 := by unfold nsq at hle; nlinarith [sq_nonneg x.1]
      have b1 := abs_le_of_sq_le_sq' s1 hρ
      have b2 := abs_le_of_sq_le_sq' s2 hρ
      exact ⟨⟨b1.1, b1.2⟩, ⟨b2.1, b2.2⟩⟩
  have hbox : volume (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ : Set (ℝ × ℝ))
      = ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (2 * ρ) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    congr 2 <;> ring
  have hle : volume {x : ℝ × ℝ | nsq x < 1}
      ≤ ∑ c ∈ T, volume (pre w (cell c)) + ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (2 * ρ) := by
    refine (measure_mono hcov).trans ?_
    refine (measure_union_le _ _).trans ?_
    rw [measure_singleton, add_zero]
    refine (measure_union_le _ _).trans ?_
    rw [hbox]
    exact add_le_add_left (measure_biUnion_finset_le _ _) _
  have hfin : ∑ c ∈ T, volume (pre w (cell c)) + ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (2 * ρ)
      ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun c _ => pre_fin' w _,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have := ENNReal.toReal_mono hfin hle
  rw [disc_area, ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun c _ => pre_fin' w _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum fun c _ => pre_fin' w _, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith)] at this
  nlinarith

end

#print axioms cell_of
#print axioms cell_disjoint
#print axioms rest_small
