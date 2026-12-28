/-
Grid points against areas, for `sampler-distance.md`.

`gsq h k` is the half-open square of side h with corner (k.1·h, k.2·h). `few_squares`: a set
whose coordinates each vary by at most h meets at most 4 of them. `count_area`: for a
measurable E inside the squares of a finite index set I, the number of corners in E times h²
is within h²·|B| of the area of E, where B holds every square of I that has a point in E and
a point outside. `mixed_frontier`: such a square holds a point of the frontier of E.
-/
import Mathlib

open MeasureTheory Set

noncomputable section

/-- The half-open grid square with corner (k.1·h, k.2·h). -/
def gsq (h : ℝ) (k : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico ((k.1 : ℝ) * h) ((k.1 + 1 : ℝ) * h) ×ˢ Ico ((k.2 : ℝ) * h) ((k.2 + 1 : ℝ) * h)

theorem corner_mem_gsq {h : ℝ} (hh : 0 < h) (k : ℤ × ℤ) :
    ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ gsq h k := by
  refine ⟨⟨le_refl _, ?_⟩, ⟨le_refl _, ?_⟩⟩ <;> nlinarith

theorem int_of_Ico {h : ℝ} (hh : 0 < h) {x : ℝ} {k j : ℤ} (hk : (k : ℝ) * h ≤ x)
    (hj : x < (j + 1 : ℝ) * h) : k ≤ j := by
  have : (k : ℝ) < j + 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have : k < j + 1 := by exact_mod_cast this
  omega

theorem gsq_disjoint {h : ℝ} (hh : 0 < h) {k j : ℤ × ℤ} (hkj : k ≠ j) :
    Disjoint (gsq h k) (gsq h j) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  refine hkj (Prod.ext ?_ ?_)
  · exact le_antisymm (int_of_Ico hh a1 b2) (int_of_Ico hh b1 a2)
  · exact le_antisymm (int_of_Ico hh a3 b4) (int_of_Ico hh b3 a4)

theorem gsq_measurable (h : ℝ) (k : ℤ × ℤ) : MeasurableSet (gsq h k) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem gsq_volume {h : ℝ} (hh : 0 < h) (k : ℤ × ℤ) : (volume (gsq h k)).toReal = h ^ 2 := by
  unfold gsq
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    ENNReal.toReal_mul]
  have e1 : ((k.1 : ℝ) + 1) * h - k.1 * h = h := by ring
  have e2 : ((k.2 : ℝ) + 1) * h - k.2 * h = h := by ring
  rw [e1, e2, ENNReal.toReal_ofReal hh.le]
  ring

theorem gsq_convex (h : ℝ) (k : ℤ × ℤ) : Convex ℝ (gsq h k) :=
  (convex_Ico _ _).prod (convex_Ico _ _)

/-- In one coordinate a set of width at most h meets at most two cells. -/
theorem few_cells {h : ℝ} (hh : 0 < h) (S : Set ℝ) (hS : ∀ x ∈ S, ∀ x' ∈ S, |x - x'| ≤ h) :
    ∃ j : ℤ, ∀ x ∈ S, ∀ k : ℤ, (k : ℝ) * h ≤ x → x < (k + 1 : ℝ) * h → k = j ∨ k = j + 1 := by
  by_cases hne : S.Nonempty
  swap
  · exact ⟨0, fun x hx => (hne ⟨x, hx⟩).elim⟩
  obtain ⟨x0, hx0⟩ := hne
  set k0 : ℤ := ⌊x0 / h⌋ with hk0
  have l0 : (k0 : ℝ) * h ≤ x0 := by
    have := Int.floor_le (x0 / h)
    rwa [le_div_iff₀ hh] at this
  have u0 : x0 < (k0 + 1 : ℝ) * h := by
    have := Int.lt_floor_add_one (x0 / h)
    rwa [div_lt_iff₀ hh] at this
  by_cases ex : ∃ x1 ∈ S, x1 < (k0 : ℝ) * h
  · obtain ⟨x1, hx1, lt1⟩ := ex
    refine ⟨k0 - 1, fun x hx k lk uk => ?_⟩
    have d1 := abs_le.mp (hS x hx x1 hx1)
    have d0 := abs_le.mp (hS x hx x0 hx0)
    have a : k ≤ k0 - 1 + 1 := by
      refine int_of_Ico hh lk ?_
      push_cast
      linarith
    have b : k0 - 1 ≤ k := by
      refine int_of_Ico hh (x := x) ?_ uk
      push_cast
      linarith
    omega
  · push Not at ex
    refine ⟨k0, fun x hx k lk uk => ?_⟩
    have d0 := abs_le.mp (hS x hx x0 hx0)
    have a : k ≤ k0 + 1 := by
      refine int_of_Ico hh lk ?_
      push_cast
      linarith
    have b : k0 ≤ k := int_of_Ico hh (ex x hx) uk
    omega

/-- A set whose coordinates each vary by at most h meets at most 4 grid squares. -/
theorem few_squares {h : ℝ} (hh : 0 < h) (S : Set (ℝ × ℝ))
    (hS : ∀ x ∈ S, ∀ x' ∈ S, |x.1 - x'.1| ≤ h ∧ |x.2 - x'.2| ≤ h) :
    ∃ F : Finset (ℤ × ℤ), F.card ≤ 4 ∧ ∀ k, (S ∩ gsq h k).Nonempty → k ∈ F := by
  obtain ⟨j1, h1⟩ := few_cells hh (Prod.fst '' S) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact (hS x hx x' hx').1)
  obtain ⟨j2, h2⟩ := few_cells hh (Prod.snd '' S) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact (hS x hx x' hx').2)
  refine ⟨({j1, j1 + 1} : Finset ℤ) ×ˢ ({j2, j2 + 1} : Finset ℤ), ?_, ?_⟩
  · rw [Finset.card_product]
    have a : ({j1, j1 + 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    have b : ({j2, j2 + 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    nlinarith
  · rintro k ⟨x, hx, ⟨a1, a2⟩, ⟨a3, a4⟩⟩
    have e1 := h1 x.1 ⟨x, hx, rfl⟩ k.1 a1 a2
    have e2 := h2 x.2 ⟨x, hx, rfl⟩ k.2 a3 a4
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨e1, e2⟩

/-- A connected set with a point in E and a point outside holds a point of the frontier. -/
theorem mixed_frontier {α : Type} [TopologicalSpace α] {s E : Set α} (hs : IsPreconnected s)
    {x x' : α} (hx : x ∈ s) (hxE : x ∈ E) (hx' : x' ∈ s) (hxE' : x' ∉ E) :
    (s ∩ frontier E).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hnf : ∀ z ∈ s, z ∉ frontier E := fun z hz hf => by
    have : z ∈ s ∩ frontier E := ⟨hz, hf⟩
    rw [hne] at this
    exact this
  have key : ∀ z ∈ s, z ∈ interior E ∨ z ∈ (closure E)ᶜ := by
    intro z hz
    by_cases hc : z ∈ closure E
    · left
      by_contra hi
      exact hnf z hz ⟨hc, hi⟩
    · exact Or.inr hc
  have h1 : x ∈ interior E := (key x hx).elim id fun h => (h (subset_closure hxE)).elim
  have h2 : x' ∈ (closure E)ᶜ :=
    (key x' hx').elim (fun h => (hxE' (interior_subset h)).elim) id
  obtain ⟨z, _, hz1, hz2⟩ := hs (interior E) (closure E)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl (fun z hz => key z hz) ⟨x, hx, h1⟩ ⟨x', hx', h2⟩
  exact hz2 (subset_closure (interior_subset hz1))

open Classical in
/-- Corners in E against the area of E. -/
theorem count_area {h : ℝ} (hh : 0 < h) (I B : Finset (ℤ × ℤ)) (E : Set (ℝ × ℝ))
    (hE : MeasurableSet E) (hsub : E ⊆ ⋃ k ∈ I, gsq h k)
    (hB : ∀ k ∈ I, (∃ x ∈ gsq h k, x ∈ E) → (∃ x ∈ gsq h k, x ∉ E) → k ∈ B) :
    |((I.filter fun k : ℤ × ℤ => ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ E).card : ℝ) * h ^ 2
      - (volume E).toReal| ≤ h ^ 2 * B.card := by
  have hfin : ∀ k, volume (E ∩ gsq h k) ≠ ⊤ := fun k => by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    unfold gsq
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfin' : ∀ k, volume (gsq h k) ≠ ⊤ := fun k => by
    unfold gsq
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hvol : (volume E).toReal = ∑ k ∈ I, (volume (E ∩ gsq h k)).toReal := by
    have e : E = ⋃ k ∈ I, E ∩ gsq h k := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, exists_and_left, exists_prop]
      exact ⟨fun hx => ⟨hx, by simpa using hsub hx⟩, fun hx => hx.1⟩
    conv_lhs => rw [e]
    rw [measure_biUnion_finset, ENNReal.toReal_sum fun k _ => hfin k]
    · intro k _ j _ hkj
      exact (gsq_disjoint hh hkj).mono inter_subset_right inter_subset_right
    · exact fun k _ => hE.inter (gsq_measurable h k)
  have hcnt : ((I.filter fun k : ℤ × ℤ => ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ E).card : ℝ) * h ^ 2
      = ∑ k ∈ I, if ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ E then h ^ 2 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hvol, hcnt, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ k ∈ I, |(if ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ E then h ^ 2 else 0)
      - (volume (E ∩ gsq h k)).toReal| ≤ if k ∈ B then h ^ 2 else 0 := by
    intro k hk
    have hv0 : 0 ≤ (volume (E ∩ gsq h k)).toReal := ENNReal.toReal_nonneg
    have hv1 : (volume (E ∩ gsq h k)).toReal ≤ h ^ 2 := by
      rw [← gsq_volume hh k]
      refine ENNReal.toReal_mono ?_ (measure_mono inter_subset_right)
      have := hfin' k
      exact this
    have hh2 : 0 ≤ h ^ 2 := by positivity
    by_cases hkB : k ∈ B
    · simp only [hkB, ↓reduceIte]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · simp only [hkB, ↓reduceIte]
      by_cases hin : ∃ x ∈ gsq h k, x ∈ E
      · have hall : gsq h k ⊆ E := by
          intro x hx
          by_contra hxE
          exact hkB (hB k hk hin ⟨x, hx, hxE⟩)
        simp only [hall (corner_mem_gsq hh k), ↓reduceIte]
        rw [inter_eq_right.mpr hall, gsq_volume hh k]
        simp
      · push Not at hin
        have hemp : E ∩ gsq h k = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          exact fun hxE hx => hin x hx hxE
        simp only [hin _ (corner_mem_gsq hh k), ↓reduceIte]
        rw [hemp]
        simp
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc : ((I.filter fun k => k ∈ B).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card fun k hk => (Finset.mem_filter.mp hk).2
  have hh2 : 0 ≤ h ^ 2 := by positivity
  nlinarith

end

#print axioms few_squares
#print axioms mixed_frontier
#print axioms count_area
