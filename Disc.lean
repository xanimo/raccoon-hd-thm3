/-
The unit disc and the cell 0 of `sampler-distance.md`.

The unit circle is covered by 4n pieces, each a graph over one coordinate of slope at most 1
on a slab of width 2/n (`circΓ`, `circ_cover`, `circ_width`). `disc_area`: the open unit disc
has area π. `disc_count`: its grid points times h² are within h²·(16n + 1) of π when 2/n ≤ h.
`zero_count`: the same for the part of the punctured disc that ymap sends into a closed
rectangle around 0, with the circle and the image of the rectangle's sides as frontier.
-/
import Cell

open MeasureTheory Set

noncomputable section

theorem graph_var1 {s t s' t' : ℝ} (h1 : s ^ 2 + t ^ 2 = 1) (h1' : s' ^ 2 + t' ^ 2 = 1)
    (hs : |s| ≤ t) (hs' : |s'| ≤ t') : |t - t'| ≤ |s - s'| := by
  have ht : 0 < t := by
    by_contra hc
    have : s = 0 := abs_eq_zero.mp (le_antisymm (hs.trans (not_lt.mp hc)) (abs_nonneg s))
    have ht0 : t = 0 := le_antisymm (not_lt.mp hc) ((abs_nonneg s).trans hs)
    rw [this, ht0] at h1
    norm_num at h1
  have ht' : 0 ≤ t' := (abs_nonneg s').trans hs'
  have hp : 0 < t + t' := by linarith
  have e : |t - t'| * |t + t'| = |s - s'| * |s + s'| := by
    rw [← abs_mul, ← abs_mul, show (t - t') * (t + t') = -((s - s') * (s + s')) by
      linear_combination h1 - h1', abs_neg]
  rw [abs_of_pos hp] at e
  have h2 : |s + s'| ≤ t + t' := (abs_add_le s s').trans (add_le_add hs hs')
  have h3 : |t - t'| * (t + t') ≤ |s - s'| * (t + t') := by
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  exact le_of_mul_le_mul_right h3 hp

theorem graph_var {e : ℝ} (he : e = 1 ∨ e = -1) {s t s' t' : ℝ} (h1 : s ^ 2 + t ^ 2 = 1)
    (h1' : s' ^ 2 + t' ^ 2 = 1) (hs : |s| ≤ e * t) (hs' : |s'| ≤ e * t') :
    |t - t'| ≤ |s - s'| := by
  rcases he with rfl | rfl
  · rw [one_mul] at hs hs'
    exact graph_var1 h1 h1' hs hs'
  · have := graph_var1 (s := s) (s' := s') (t := -t) (t' := -t') (by rw [neg_sq]; exact h1)
      (by rw [neg_sq]; exact h1') (by linarith) (by linarith)
    rwa [show -t - -t' = -(t - t') by ring, abs_neg] at this

/-- The pieces of the unit circle: which coordinate is free, a sign and an index. -/
def circΓ (n : ℕ) (i : Bool × Bool × Fin n) : Set (ℝ × ℝ) :=
  if i.1 then {x | nsq x = 1 ∧ |x.1| ≤ (if i.2.1 then 1 else -1) * x.2 ∧
      -1 + i.2.2 * ((1 - -1) / n) ≤ x.1 ∧ x.1 ≤ -1 + (i.2.2 + 1) * ((1 - -1) / n)}
  else {x | nsq x = 1 ∧ |x.2| ≤ (if i.2.1 then 1 else -1) * x.1 ∧
      -1 + i.2.2 * ((1 - -1) / n) ≤ x.2 ∧ x.2 ≤ -1 + (i.2.2 + 1) * ((1 - -1) / n)}

theorem circ_cover {n : ℕ} (hn : 0 < n) {x : ℝ × ℝ} (hx : nsq x = 1) : ∃ i, x ∈ circΓ n i := by
  have hx' : x.1 ^ 2 + x.2 ^ 2 = 1 := hx
  have s1 : x.1 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg x.2]
  have s2 : x.2 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg x.1]
  have b1 := abs_le_of_sq_le_sq' s1 zero_le_one
  have b2 := abs_le_of_sq_le_sq' s2 zero_le_one
  rcases le_total |x.1| |x.2| with hle | hle
  · obtain ⟨j, j1, j2⟩ := piece (p := -1) (q := 1) (by norm_num) hn ⟨b1.1, b1.2⟩
    rcases abs_cases x.2 with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨(true, true, j), by simp only [circΓ, ↓reduceIte]; exact ⟨hx, by linarith, j1, j2⟩⟩
    · exact ⟨(true, false, j), by
        simp only [circΓ, ↓reduceIte, Bool.false_eq_true]; exact ⟨hx, by linarith, j1, j2⟩⟩
  · obtain ⟨j, j1, j2⟩ := piece (p := -1) (q := 1) (by norm_num) hn ⟨b2.1, b2.2⟩
    rcases abs_cases x.1 with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨(false, true, j), by
        simp only [circΓ, ↓reduceIte, Bool.false_eq_true]; exact ⟨hx, by linarith, j1, j2⟩⟩
    · exact ⟨(false, false, j), by
        simp only [circΓ, ↓reduceIte, Bool.false_eq_true]; exact ⟨hx, by linarith, j1, j2⟩⟩

theorem circ_width {h : ℝ} {n : ℕ} (hnh : (1 - -1 : ℝ) / n ≤ h) (i : Bool × Bool × Fin n) :
    ∀ x ∈ circΓ n i, ∀ x' ∈ circΓ n i, |x.1 - x'.1| ≤ h ∧ |x.2 - x'.2| ≤ h := by
  obtain ⟨s, e, j⟩ := i
  intro x hx x' hx'
  have he : (if e then (1 : ℝ) else -1) = 1 ∨ (if e then (1 : ℝ) else -1) = -1 := by
    cases e <;> simp
  cases s
  · simp only [circΓ, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hx hx'
    obtain ⟨c, g, l, u⟩ := hx
    obtain ⟨c', g', l', u'⟩ := hx'
    have hf : |x.2 - x'.2| ≤ h := (abs_le.mpr ⟨by linarith, by linarith⟩).trans hnh
    refine ⟨?_, hf⟩
    refine (graph_var he (s := x.2) (s' := x'.2) ?_ ?_ g g').trans hf
    · unfold nsq at c; linarith
    · unfold nsq at c'; linarith
  · simp only [circΓ, ↓reduceIte, mem_ofPred_eq] at hx hx'
    obtain ⟨c, g, l, u⟩ := hx
    obtain ⟨c', g', l', u'⟩ := hx'
    have hf : |x.1 - x'.1| ≤ h := (abs_le.mpr ⟨by linarith, by linarith⟩).trans hnh
    exact ⟨hf, (graph_var he c c' g g').trans hf⟩

theorem nsq_continuous : Continuous nsq := by
  unfold nsq
  fun_prop

theorem disc_area : (volume {x : ℝ × ℝ | nsq x < 1}).toReal = Real.pi := by
  have hm : MeasurableSet {x : ℝ × ℝ | nsq x < 1} :=
    (isOpen_lt nsq_continuous continuous_const).measurableSet
  have hpre := Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet
  have hset : Complex.measurableEquivRealProd ⁻¹' {x : ℝ × ℝ | nsq x < 1}
      = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    have e : nsq (Complex.measurableEquivRealProd z) = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [nsq, Complex.measurableEquivRealProd, sq]
    rw [e]
    exact sq_lt_one_iff₀ (norm_nonneg z)
  rw [hset, Complex.volume_ball] at hpre
  rw [← hpre]
  simp

open Classical in
/-- The grid points of the open unit disc against π. -/
theorem disc_count {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) (hnh : (1 - -1 : ℝ) / n ≤ h)
    (I : Finset (ℤ × ℤ)) (hsub : {x : ℝ × ℝ | nsq x < 1} ⊆ ⋃ k ∈ I, gsq h k) :
    |((I.filter fun k : ℤ × ℤ =>
        ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ {x : ℝ × ℝ | nsq x < 1}).card : ℝ) * h ^ 2
      - Real.pi| ≤ h ^ 2 * (16 * n + 1) := by
  have hm : MeasurableSet {x : ℝ × ℝ | nsq x < 1} :=
    (isOpen_lt nsq_continuous continuous_const).measurableSet
  have key := frontier_count hh hm (circΓ n) (fun z hz => by
    have : nsq z ∈ frontier (Iio (1 : ℝ)) :=
      frontier_preimage_at (S := Iio (1 : ℝ)) nsq_continuous.continuousAt hz
    rw [frontier_Iio] at this
    exact Or.inr (circ_cover hn this)) (circ_width hnh) I hsub
  have hc : (Fintype.card (Bool × Bool × Fin n) : ℝ) = 4 * n := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  rw [hc, disc_area] at key
  have e : h ^ 2 * (4 * (4 * (n : ℝ)) + 1) = h ^ 2 * (16 * n + 1) := by ring
  rw [← e]
  exact key

open Classical in
/-- The count for the cell 0: a closed rectangle around 0 with sides between radii a and b. -/
theorem zero_count {h w : ℝ} (hh : 0 < h) (hw : 0 < w) {p q : ℝ × ℝ} (hp1 : p.1 < 0)
    (hq1 : 0 < q.1) (hp2 : p.2 < 0) (hq2 : 0 < q.2) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hR : ∀ y ∈ Icc p.1 q.1 ×ˢ Icc p.2 q.2, (y.1 = p.1 ∨ y.1 = q.1 ∨ y.2 = p.2 ∨ y.2 = q.2) →
      a ^ 2 ≤ nsq y ∧ nsq y ≤ b ^ 2)
    {n : ℕ} (hn : 0 < n)
    (hd1 : phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) * ((q.1 - p.1) / n) ≤ h)
    (hd2 : phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) * ((q.2 - p.2) / n) ≤ h)
    {n' : ℕ} (hn' : 0 < n') (hnh : (1 - -1 : ℝ) / n' ≤ h) (I : Finset (ℤ × ℤ))
    (hsub : {x : ℝ × ℝ | nsq x < 1} ⊆ ⋃ k ∈ I, gsq h k) :
    |((I.filter fun k : ℤ × ℤ => ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈
        nsq ⁻¹' Ioo 0 1 ∩ ymap w ⁻¹' (Icc p.1 q.1 ×ˢ Icc p.2 q.2)).card : ℝ) * h ^ 2
      - (volume (nsq ⁻¹' Ioo 0 1 ∩ ymap w ⁻¹' (Icc p.1 q.1 ×ˢ Icc p.2 q.2))).toReal|
      ≤ h ^ 2 * (16 * n + 16 * n' + 1) := by
  have h1 : p.1 < q.1 := by linarith
  have h2 : p.2 < q.2 := by linarith
  have hmR : MeasurableSet (Icc p.1 q.1 ×ˢ Icc p.2 q.2) := measurableSet_Icc.prod measurableSet_Icc
  have hm : MeasurableSet (nsq ⁻¹' Ioo 0 1 ∩ ymap w ⁻¹' (Icc p.1 q.1 ×ˢ Icc p.2 q.2)) :=
    (nsq_continuous.measurable measurableSet_Ioo).inter ((ymap_measurable w) hmR)
  have h0 : (0 : ℝ × ℝ) ∉ frontier (Icc p.1 q.1 ×ˢ Icc p.2 q.2) := fun hc => by
    rcases (rect_frontier h1 h2 hc).2 with e | e | e | e <;> simp at e <;> linarith
  have key := frontier_count hh hm
    (Sum.elim (fun i => psi w '' rectΓ p q n i) (circΓ n')) (fun z hz => by
      rcases frontier_inter_subset _ _ hz with ⟨hz1, _⟩ | ⟨_, hz2⟩
      · have : nsq z ∈ frontier (Ioo (0 : ℝ) 1) :=
          frontier_preimage_at (S := Ioo (0 : ℝ) 1) nsq_continuous.continuousAt hz1
        rw [frontier_Ioo zero_lt_one] at this
        rcases this with e | e
        · left
          by_contra hne
          exact (nsq_pos_of_ne hne).ne' e
        · obtain ⟨i, hi⟩ := circ_cover hn' e
          exact Or.inr ⟨Sum.inr i, hi⟩
      · rcases frontier_pre hw h0 hz2 with rfl | ⟨y, hy, rfl⟩
        · exact Or.inl rfl
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (rectΓ_cover h1 h2 hn hy)
          exact Or.inr ⟨Sum.inl i, y, hi, rfl⟩)
    (fun i => by
      cases i with
      | inl i => exact psi_piece hw ha hb (rectΓ_psi h1 h2 ha hR hn hd1 hd2 hw i)
      | inr i => exact circ_width hnh i)
    I (fun x hx => hsub (show nsq x < 1 from hx.1.2))
  have hc : (Fintype.card ((Bool × Bool × Fin n) ⊕ (Bool × Bool × Fin n')) : ℝ)
      = 4 * n + 4 * n' := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  rw [hc] at key
  have e : h ^ 2 * (4 * (4 * (n : ℝ) + 4 * n') + 1) = h ^ 2 * (16 * n + 16 * n' + 1) := by ring
  rw [← e]
  convert key

end

#print axioms disc_area
#print axioms disc_count
#print axioms zero_count
