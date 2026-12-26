/-
The count for one cell of `sampler-distance.md`.

`pre_count`: if the frontier of S is covered by finitely many pieces, each between radii a and
b and short enough that psi moves it by at most h, then the grid points in ymap⁻¹(S) times h²
are within h²·(4·pieces + 1) of its area. `rect_count`: for a closed rectangle between radii
a and b, with each side cut into n pieces, that is h²·(16n + 1). `frame_area` bounds the area
between the preimages of two nested sets, and `sandwich` puts a count that lies between the
counts of two sets against an area that lies between their areas.
-/
import Grid
import Area

open MeasureTheory Set

noncomputable section

theorem ymap_measurable (w : ℝ) : Measurable (ymap w) := by
  unfold ymap nsq
  fun_prop

open Classical in
theorem pre_count {h w : ℝ} (hh : 0 < h) (hw : 0 < w) {S : Set (ℝ × ℝ)} (hm : MeasurableSet S)
    (h0 : (0 : ℝ × ℝ) ∉ frontier S) {ι : Type} [Fintype ι] (Γ : ι → Set (ℝ × ℝ))
    (hcov : frontier S ⊆ ⋃ i, Γ i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hΓ : ∀ i, ∀ y ∈ Γ i, ∀ y' ∈ Γ i, a ^ 2 ≤ nsq y ∧ nsq y ≤ b ^ 2 ∧
      phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2)
        * Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2 - y'.2) ^ 2) ≤ h)
    (I : Finset (ℤ × ℤ)) (hsub : ymap w ⁻¹' S ⊆ ⋃ k ∈ I, gsq h k) :
    |((I.filter fun k : ℤ × ℤ => ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ ymap w ⁻¹' S).card : ℝ) * h ^ 2
      - (volume (ymap w ⁻¹' S)).toReal| ≤ h ^ 2 * (4 * Fintype.card ι + 1) := by
  have hF : ∀ i, ∃ F : Finset (ℤ × ℤ), F.card ≤ 4 ∧
      ∀ k, (psi w '' Γ i ∩ gsq h k).Nonempty → k ∈ F := fun i => few_squares hh _ (by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    obtain ⟨h1, h2, h3⟩ := hΓ i y hy y' hy'
    obtain ⟨g1, g2, _⟩ := hΓ i y' hy' y hy
    have := psi_lip hw ha h1 g1 h2 g2 hb
    exact ⟨this.1.trans h3, this.2.trans h3⟩)
  choose F hF4 hFk using hF
  set B : Finset (ℤ × ℤ) := (Finset.univ.biUnion F) ∪ {(0, 0)} with hBdef
  have hBc : (B.card : ℝ) ≤ 4 * Fintype.card ι + 1 := by
    have h1 : B.card ≤ (Finset.univ.biUnion F).card + 1 :=
      (Finset.card_union_le _ _).trans (by simp)
    have h2 : (Finset.univ.biUnion F).card ≤ ∑ i, (F i).card := Finset.card_biUnion_le
    have h3 : ∑ i, (F i).card ≤ ∑ _i : ι, 4 := Finset.sum_le_sum fun i _ => hF4 i
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    have : B.card ≤ 4 * Fintype.card ι + 1 := by omega
    exact_mod_cast this
  have hz0 : (0 : ℝ × ℝ) ∈ gsq h (0, 0) := by
    have := corner_mem_gsq hh (0, 0)
    rw [← Prod.mk_zero_zero]
    simpa using this
  refine (count_area hh I B _ ((ymap_measurable w) hm) hsub ?_).trans
    (mul_le_mul_of_nonneg_left hBc (sq_nonneg h))
  rintro k hk ⟨x, hx, hxE⟩ ⟨x', hx', hxE'⟩
  obtain ⟨z, hz, hzf⟩ :=
    mixed_frontier (gsq_convex h k).isPreconnected hx hxE hx' hxE'
  rcases frontier_pre hw h0 hzf with rfl | ⟨y, hy, rfl⟩
  · have hk0 : k = (0, 0) := by
      by_contra hne
      exact Set.disjoint_left.mp (gsq_disjoint hh hne) hz hz0
    rw [hBdef, hk0]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hFk i k ⟨_, ⟨y, hi, rfl⟩, hz⟩⟩)

/-- A point of [p, q] lies in one of n equal pieces. -/
theorem piece {p q : ℝ} (hpq : p < q) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc p q) :
    ∃ j : Fin n, p + j * ((q - p) / n) ≤ t ∧ t ≤ p + (j + 1) * ((q - p) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set d := (q - p) / n with hd
  have hd0 : 0 < d := div_pos (by linarith) hn'
  have hnd : n * d = q - p := by
    rw [hd]
    field_simp
  by_cases htq : t = q
  · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · have : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub (by omega)]
        simp
      simp only [this]
      nlinarith
    · have : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub (by omega)]
        simp
      simp only [this]
      nlinarith
  · have hlt : t < q := lt_of_le_of_ne ht.2 htq
    have hq0 : 0 ≤ (t - p) / d := div_nonneg (by linarith [ht.1]) hd0.le
    have hj : ⌊(t - p) / d⌋₊ < n := by
      rw [Nat.floor_lt hq0, div_lt_iff₀ hd0]
      linarith
    refine ⟨⟨⌊(t - p) / d⌋₊, hj⟩, ?_, ?_⟩
    · have := Nat.floor_le hq0
      rw [le_div_iff₀ hd0] at this
      simp only
      linarith
    · have := Nat.lt_floor_add_one ((t - p) / d)
      rw [div_lt_iff₀ hd0] at this
      simp only
      linarith

theorem piece_in {p q : ℝ} (hpq : p < q) {n : ℕ} (hn : 0 < n) (j : Fin n) {t : ℝ}
    (h1 : p + j * ((q - p) / n) ≤ t) (h2 : t ≤ p + (j + 1) * ((q - p) / n)) : t ∈ Icc p q := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : 0 < (q - p) / n := div_pos (by linarith) hn'
  have hnd : n * ((q - p) / n) = q - p := by field_simp
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  constructor
  · nlinarith
  · nlinarith

open Classical in
/-- The count for a closed rectangle between radii a and b. -/
theorem rect_count {h w : ℝ} (hh : 0 < h) (hw : 0 < w) {p q : ℝ × ℝ} (h1 : p.1 < q.1)
    (h2 : p.2 < q.2) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hR : ∀ y ∈ Icc p.1 q.1 ×ˢ Icc p.2 q.2, a ^ 2 ≤ nsq y ∧ nsq y ≤ b ^ 2)
    {n : ℕ} (hn : 0 < n)
    (hd1 : phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) * ((q.1 - p.1) / n) ≤ h)
    (hd2 : phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) * ((q.2 - p.2) / n) ≤ h)
    (I : Finset (ℤ × ℤ))
    (hsub : ymap w ⁻¹' (Icc p.1 q.1 ×ˢ Icc p.2 q.2) ⊆ ⋃ k ∈ I, gsq h k) :
    |((I.filter fun k : ℤ × ℤ =>
        ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ ymap w ⁻¹' (Icc p.1 q.1 ×ˢ Icc p.2 q.2)).card : ℝ) * h ^ 2
      - (volume (ymap w ⁻¹' (Icc p.1 q.1 ×ˢ Icc p.2 q.2))).toReal| ≤ h ^ 2 * (16 * n + 1) := by
  set R : Set (ℝ × ℝ) := Icc p.1 q.1 ×ˢ Icc p.2 q.2 with hRdef
  set Λ := phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg (phi_pos w (by positivity)).le (by positivity)
  set d1 := (q.1 - p.1) / n with hd1def
  set d2 := (q.2 - p.2) / n with hd2def
  have hfr : frontier R ⊆ R := isClosed_Icc.prod isClosed_Icc |>.frontier_subset
  have h0 : (0 : ℝ × ℝ) ∉ frontier R := fun hc => by
    have := (hR 0 (hfr hc)).1
    have e : nsq (0 : ℝ × ℝ) = 0 := by simp [nsq]
    rw [e] at this
    nlinarith [sq_pos_of_pos ha]
  -- the pieces: a side, an end and an index
  let Γ : Bool × Bool × Fin n → Set (ℝ × ℝ) := fun i =>
    if i.1 then {y | y.1 = (if i.2.1 then q.1 else p.1) ∧
        p.2 + i.2.2 * d2 ≤ y.2 ∧ y.2 ≤ p.2 + (i.2.2 + 1) * d2}
    else {y | y.2 = (if i.2.1 then q.2 else p.2) ∧
        p.1 + i.2.2 * d1 ≤ y.1 ∧ y.1 ≤ p.1 + (i.2.2 + 1) * d1}
  have hcov : frontier R ⊆ ⋃ i, Γ i := by
    intro y hy
    have hyR := hfr hy
    rw [hRdef, frontier_prod_eq, closure_Icc, closure_Icc, frontier_Icc h1.le,
      frontier_Icc h2.le] at hy
    rw [mem_iUnion]
    rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · obtain ⟨j, j1, j2⟩ := piece h1 hn hy1
      rcases hy2 with e | e
      · exact ⟨(false, false, j), by simp only [Γ]; exact ⟨e, j1, j2⟩⟩
      · exact ⟨(false, true, j), by simp only [Γ]; exact ⟨e, j1, j2⟩⟩
    · obtain ⟨j, j1, j2⟩ := piece h2 hn hy2
      rcases hy1 with e | e
      · exact ⟨(true, false, j), by simp only [Γ]; exact ⟨e, j1, j2⟩⟩
      · exact ⟨(true, true, j), by simp only [Γ]; exact ⟨e, j1, j2⟩⟩
  have hΓ : ∀ i, ∀ y ∈ Γ i, ∀ y' ∈ Γ i, a ^ 2 ≤ nsq y ∧ nsq y ≤ b ^ 2 ∧
      Λ * Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2 - y'.2) ^ 2) ≤ h := by
    rintro ⟨s, e, j⟩ y hy y' hy'
    cases s
    · simp only [Γ, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hy hy'
      obtain ⟨e1, l1, u1⟩ := hy
      obtain ⟨e1', l1', u1'⟩ := hy'
      have hyR : y ∈ R := by
        refine ⟨piece_in h1 hn j l1 u1, ?_⟩
        rw [e1]
        cases e <;> simp [h2.le]
      refine ⟨(hR y hyR).1, (hR y hyR).2, ?_⟩
      have : Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2 - y'.2) ^ 2) ≤ d1 := by
        rw [e1, e1', sub_self]
        have hd0 : 0 ≤ d1 := by linarith
        refine Real.sqrt_le_iff.mpr ⟨hd0, ?_⟩
        nlinarith
      exact (mul_le_mul_of_nonneg_left this hΛ0).trans hd1
    · simp only [Γ, ↓reduceIte, mem_ofPred_eq] at hy hy'
      obtain ⟨e1, l1, u1⟩ := hy
      obtain ⟨e1', l1', u1'⟩ := hy'
      have hyR : y ∈ R := by
        refine ⟨?_, piece_in h2 hn j l1 u1⟩
        rw [e1]
        cases e <;> simp [h1.le]
      refine ⟨(hR y hyR).1, (hR y hyR).2, ?_⟩
      have : Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2 - y'.2) ^ 2) ≤ d2 := by
        rw [e1, e1', sub_self]
        have hd0 : 0 ≤ d2 := by linarith
        refine Real.sqrt_le_iff.mpr ⟨hd0, ?_⟩
        nlinarith
      exact (mul_le_mul_of_nonneg_left this hΛ0).trans hd2
  have hm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have key := pre_count hh hw hm h0 Γ hcov ha hb hΓ I hsub
  have hc : (Fintype.card (Bool × Bool × Fin n) : ℝ) = 4 * n := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  rw [hc] at key
  have e : h ^ 2 * (4 * (4 * (n : ℝ)) + 1) = h ^ 2 * (16 * n + 1) := by ring
  rw [← e]
  exact key

/-- For S away from 0 the preimage is inside the punctured disc. -/
theorem pre_eq {w : ℝ} (hw : 0 < w) {S : Set (ℝ × ℝ)} (hS : ∀ y ∈ S, 0 < nsq y) :
    ymap w ⁻¹' S = {x | 0 < nsq x ∧ nsq x < 1 ∧ ymap w x ∈ S} := by
  ext x
  constructor
  · intro hx
    have hy := hS _ hx
    have h1 : nsq x < 1 := by
      by_contra hc
      rw [ymap_outside w hw (not_lt.mp hc)] at hy
      simp [nsq] at hy
    have h0 : 0 < nsq x := by
      by_contra hc
      have hx0 : x = 0 := by
        by_contra hne
        exact hc (nsq_pos_of_ne hne)
      rw [hx0] at hy
      simp [ymap, nsq] at hy
    exact ⟨h0, h1, hx⟩
  · exact fun hx => hx.2.2

theorem pre_fin {w : ℝ} (hw : 0 < w) {S : Set (ℝ × ℝ)} (hm : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (hS : ∀ y ∈ S, 0 < nsq y) : volume (ymap w ⁻¹' S) ≠ ⊤ := by
  rw [pre_eq hw hS, area_pre hw hm hS]
  have h2w : 0 < 2 * w := by positivity
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / (2 * w))) hfin) ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hm fun y hy => ENNReal.ofReal_le_ofReal ?_
  refine div_le_div_of_nonneg_right ?_ h2w.le
  refine (Real.exp_le_exp.mpr ?_).trans_eq Real.exp_zero
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hS y hy]) h2w.le

/-- The area between the preimages of two nested sets. -/
theorem frame_area {w : ℝ} (hw : 0 < w) {S T : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : S ⊆ T) (hfin : volume T ≠ ⊤) {a b : ℝ} (ha : 0 < a)
    (hb : ∀ y ∈ T, a ^ 2 ≤ nsq y ∧ nsq y ≤ b ^ 2) :
    (volume (ymap w ⁻¹' T)).toReal - (volume (ymap w ⁻¹' S)).toReal
      ≤ Real.exp (-a ^ 2 / (2 * w)) / (2 * w) * ((volume T).toReal - (volume S).toReal) := by
  have hposT : ∀ y ∈ T, 0 < nsq y := fun y hy => lt_of_lt_of_le (by positivity) (hb y hy).1
  have hfS : volume S ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hST)
  have hfD : volume (T \ S) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono diff_subset)
  have hu : ymap w ⁻¹' T = ymap w ⁻¹' S ∪ ymap w ⁻¹' (T \ S) := by
    rw [← preimage_union, union_diff_cancel hST]
  have hd : Disjoint (ymap w ⁻¹' S) (ymap w ⁻¹' (T \ S)) :=
    (disjoint_sdiff_right).preimage _
  have e1 : (volume (ymap w ⁻¹' T)).toReal
      = (volume (ymap w ⁻¹' S)).toReal + (volume (ymap w ⁻¹' (T \ S))).toReal := by
    rw [hu, measure_union hd ((ymap_measurable w) (hT.diff hS)), ENNReal.toReal_add
      (pre_fin hw hS hfS fun y hy => hposT y (hST hy))
      (pre_fin hw (hT.diff hS) hfD fun y hy => hposT y hy.1)]
  have e2 := (area_bounds hw (hT.diff hS) hfD ha fun y hy => hb y hy.1).2
  have hposD : ∀ y ∈ T \ S, 0 < nsq y := fun y hy => hposT y hy.1
  rw [← pre_eq hw hposD] at e2
  have e3 : (volume (T \ S)).toReal = (volume T).toReal - (volume S).toReal := by
    rw [measure_diff hST hS.nullMeasurableSet hfS, ENNReal.toReal_sub_of_le (measure_mono hST) hfin]
  rw [e3] at e2
  linarith

/-- A count between two counts against an area between two areas. -/
theorem sandwich {m mlo mhi A Alo Ahi K t : ℝ} (ht : 0 ≤ t) (h1 : |mlo * t - Alo| ≤ K)
    (h2 : |mhi * t - Ahi| ≤ K) (hm1 : mlo ≤ m) (hm2 : m ≤ mhi) (hA1 : Alo ≤ A) (hA2 : A ≤ Ahi) :
    |m * t - A| ≤ K + (Ahi - Alo) := by
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have b1 := mul_le_mul_of_nonneg_right hm1 ht
  have b2 := mul_le_mul_of_nonneg_right hm2 ht
  rw [abs_le]
  constructor <;> linarith

end

#print axioms pre_count
#print axioms rect_count
#print axioms frame_area
#print axioms sandwich
