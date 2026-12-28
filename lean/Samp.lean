/-
The cells of `sampler-distance.md` and the count for one of them.

`cell c` is c + [−1/2, 1/2)², `cellP δ c` and `cellM δ c` are the closed squares wider and
narrower by δ on each side. `pt h k` is the grid point of index k, `box N` the indices from
−N to N − 1 in each coordinate and `cnt h I S` the number of grid points of I in S.
`disc_cover`: with N·h = 1 the squares of `box N` cover the open unit disc. `cell_dev`: a
count m between the counts of the preimages of `cellM` and `cellP` has m·h² within
h²·(16n + 1) + 8δ·exp(−a²/(2w))/(2w) of the area of the preimage of the cell.
`cellP_radii` gives the radii of a cell from the sup norm of its index, and `ncnt_between`
puts the sampler's count for a cell between those two counts when it rounds correctly
outside δ of the half-integers.
-/
import Cell

open MeasureTheory Set

noncomputable section

def pt (h : ℝ) (k : ℤ × ℤ) : ℝ × ℝ := ((k.1 : ℝ) * h, (k.2 : ℝ) * h)

def cell (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico ((c.1 : ℝ) - 1 / 2) (c.1 + 1 / 2) ×ˢ Ico ((c.2 : ℝ) - 1 / 2) (c.2 + 1 / 2)

def cellP (δ : ℝ) (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Icc ((c.1 : ℝ) - 1 / 2 - δ) (c.1 + 1 / 2 + δ) ×ˢ Icc ((c.2 : ℝ) - 1 / 2 - δ) (c.2 + 1 / 2 + δ)

def cellM (δ : ℝ) (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Icc ((c.1 : ℝ) - 1 / 2 + δ) (c.1 + 1 / 2 - δ) ×ˢ Icc ((c.2 : ℝ) - 1 / 2 + δ) (c.2 + 1 / 2 - δ)

def box (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (-(N : ℤ)) N ×ˢ Finset.Ico (-(N : ℤ)) N

open Classical in
def cnt (h : ℝ) (I : Finset (ℤ × ℤ)) (S : Set (ℝ × ℝ)) : ℕ := (I.filter fun k => pt h k ∈ S).card

theorem cellM_sub_cell {δ : ℝ} (hδ : 0 < δ) (c : ℤ × ℤ) : cellM δ c ⊆ cell c := by
  rintro y ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem cell_sub_cellP {δ : ℝ} (hδ : 0 < δ) (c : ℤ × ℤ) : cell c ⊆ cellP δ c := by
  rintro y ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem cell_measurable (c : ℤ × ℤ) : MeasurableSet (cell c) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem cellP_measurable (δ : ℝ) (c : ℤ × ℤ) : MeasurableSet (cellP δ c) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem cellM_measurable (δ : ℝ) (c : ℤ × ℤ) : MeasurableSet (cellM δ c) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem cellP_volume {δ : ℝ} (hδ : 0 < δ) (c : ℤ × ℤ) :
    volume (cellP δ c) = ENNReal.ofReal (1 + 2 * δ) * ENNReal.ofReal (1 + 2 * δ) := by
  unfold cellP
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  congr 2 <;> ring

theorem cellM_volume (δ : ℝ) (c : ℤ × ℤ) :
    volume (cellM δ c) = ENNReal.ofReal (1 - 2 * δ) * ENNReal.ofReal (1 - 2 * δ) := by
  unfold cellM
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  congr 2 <;> ring

/-- With N·h = 1 the squares of the box cover the open unit disc. -/
theorem disc_cover {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : (N : ℝ) * h = 1) :
    {x : ℝ × ℝ | nsq x < 1} ⊆ ⋃ k ∈ box N, gsq h k := by
  intro x hx
  have hx' : x.1 ^ 2 + x.2 ^ 2 < 1 := hx
  have s1 : x.1 ^ 2 < 1 ^ 2 := by nlinarith [sq_nonneg x.2]
  have s2 : x.2 ^ 2 < 1 ^ 2 := by nlinarith [sq_nonneg x.1]
  have b1 := abs_lt_of_sq_lt_sq' s1 zero_le_one
  have b2 := abs_lt_of_sq_lt_sq' s2 zero_le_one
  have one : ∀ t : ℝ, -1 < t → t < 1 → -(N : ℤ) ≤ ⌊t / h⌋ ∧ ⌊t / h⌋ < (N : ℤ) ∧
      (⌊t / h⌋ : ℝ) * h ≤ t ∧ t < ((⌊t / h⌋ : ℝ) + 1) * h := by
    intro t t1 t2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.le_floor, le_div_iff₀ hh]
      push_cast
      linarith
    · rw [Int.floor_lt, div_lt_iff₀ hh]
      push_cast
      linarith
    · have := Int.floor_le (t / h)
      rwa [le_div_iff₀ hh] at this
    · have := Int.lt_floor_add_one (t / h)
      rwa [div_lt_iff₀ hh] at this
  obtain ⟨p1, p2, p3, p4⟩ := one x.1 b1.1 b1.2
  obtain ⟨q1, q2, q3, q4⟩ := one x.2 b2.1 b2.2
  simp only [mem_iUnion, exists_prop]
  refine ⟨(⌊x.1 / h⌋, ⌊x.2 / h⌋), ?_, ⟨⟨p3, p4⟩, ⟨q3, q4⟩⟩⟩
  simp only [box, Finset.mem_product, Finset.mem_Ico]
  exact ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩

open Classical in
/-- The count for one cell. -/
theorem cell_dev {h w : ℝ} (hh : 0 < h) (hw : 0 < w) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (c : ℤ × ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hR : ∀ y ∈ cellP δ c, a ^ 2 ≤ nsq y ∧ nsq y ≤ b ^ 2) {n : ℕ} (hn : 0 < n)
    (hd : phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) * ((1 + 2 * δ) / n) ≤ h)
    (I : Finset (ℤ × ℤ)) (hsub : ymap w ⁻¹' cellP δ c ⊆ ⋃ k ∈ I, gsq h k) {m : ℝ}
    (hm1 : (cnt h I (ymap w ⁻¹' cellM δ c) : ℝ) ≤ m)
    (hm2 : m ≤ cnt h I (ymap w ⁻¹' cellP δ c)) :
    |m * h ^ 2 - (volume (ymap w ⁻¹' cell c)).toReal|
      ≤ h ^ 2 * (16 * n + 1) + Real.exp (-a ^ 2 / (2 * w)) / (2 * w) * (8 * δ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΛ0 : 0 ≤ phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) :=
    mul_nonneg (phi_pos w (by positivity)).le (by positivity)
  have hMP : cellM δ c ⊆ cellP δ c := (cellM_sub_cell hδ0 c).trans (cell_sub_cellP hδ0 c)
  have kP : |((cnt h I (ymap w ⁻¹' cellP δ c) : ℕ) : ℝ) * h ^ 2
      - (volume (ymap w ⁻¹' cellP δ c)).toReal| ≤ h ^ 2 * (16 * n + 1) := by
    refine rect_count hh hw (p := ((c.1 : ℝ) - 1 / 2 - δ, (c.2 : ℝ) - 1 / 2 - δ))
      (q := ((c.1 : ℝ) + 1 / 2 + δ, (c.2 : ℝ) + 1 / 2 + δ)) (by simp; linarith) (by simp; linarith)
      ha hb hR hn ?_ ?_ I hsub
    · have e : ((c.1 : ℝ) + 1 / 2 + δ, (c.2 : ℝ) + 1 / 2 + δ).1
          - ((c.1 : ℝ) - 1 / 2 - δ, (c.2 : ℝ) - 1 / 2 - δ).1 = 1 + 2 * δ := by simp; ring
      rw [e]
      exact hd
    · have e : ((c.1 : ℝ) + 1 / 2 + δ, (c.2 : ℝ) + 1 / 2 + δ).2
          - ((c.1 : ℝ) - 1 / 2 - δ, (c.2 : ℝ) - 1 / 2 - δ).2 = 1 + 2 * δ := by simp; ring
      rw [e]
      exact hd
  have hdM : phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) * ((1 - 2 * δ) / n) ≤ h := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hΛ0) hd
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have kM : |((cnt h I (ymap w ⁻¹' cellM δ c) : ℕ) : ℝ) * h ^ 2
      - (volume (ymap w ⁻¹' cellM δ c)).toReal| ≤ h ^ 2 * (16 * n + 1) := by
    refine rect_count hh hw (p := ((c.1 : ℝ) - 1 / 2 + δ, (c.2 : ℝ) - 1 / 2 + δ))
      (q := ((c.1 : ℝ) + 1 / 2 - δ, (c.2 : ℝ) + 1 / 2 - δ)) (by simp; linarith) (by simp; linarith)
      ha hb (fun y hy => hR y (hMP hy)) hn ?_ ?_ I
      ((preimage_mono hMP).trans hsub)
    · have e : ((c.1 : ℝ) + 1 / 2 - δ, (c.2 : ℝ) + 1 / 2 - δ).1
          - ((c.1 : ℝ) - 1 / 2 + δ, (c.2 : ℝ) - 1 / 2 + δ).1 = 1 - 2 * δ := by simp; ring
      rw [e]
      exact hdM
    · have e : ((c.1 : ℝ) + 1 / 2 - δ, (c.2 : ℝ) + 1 / 2 - δ).2
          - ((c.1 : ℝ) - 1 / 2 + δ, (c.2 : ℝ) - 1 / 2 + δ).2 = 1 - 2 * δ := by simp; ring
      rw [e]
      exact hdM
  have hfinP : volume (cellP δ c) ≠ ⊤ := by
    rw [cellP_volume hδ0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hposP : ∀ y ∈ cellP δ c, 0 < nsq y := fun y hy =>
    lt_of_lt_of_le (by positivity) (hR y hy).1
  have hpreP := pre_fin hw (cellP_measurable δ c) hfinP hposP
  have A1 : (volume (ymap w ⁻¹' cellM δ c)).toReal ≤ (volume (ymap w ⁻¹' cell c)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top hpreP
      (measure_mono (preimage_mono (cell_sub_cellP hδ0 c))))
      (measure_mono (preimage_mono (cellM_sub_cell hδ0 c)))
  have A2 : (volume (ymap w ⁻¹' cell c)).toReal ≤ (volume (ymap w ⁻¹' cellP δ c)).toReal :=
    ENNReal.toReal_mono hpreP (measure_mono (preimage_mono (cell_sub_cellP hδ0 c)))
  have hs := sandwich (sq_nonneg h) kM kP hm1 hm2 A1 A2
  have hf := frame_area hw (cellM_measurable δ c) (cellP_measurable δ c) hMP hfinP ha hR
  have hv : (volume (cellP δ c)).toReal - (volume (cellM δ c)).toReal = 8 * δ := by
    rw [cellP_volume hδ0, cellM_volume, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hv] at hf
  linarith

/-- Radii of a cell whose index has sup norm K ≥ 1. -/
theorem cellP_radii {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (c : ℤ × ℤ) {K : ℝ} (hK : 1 ≤ K)
    (h1 : |(c.1 : ℝ)| ≤ K) (h2 : |(c.2 : ℝ)| ≤ K) (he : |(c.1 : ℝ)| = K ∨ |(c.2 : ℝ)| = K)
    {y : ℝ × ℝ} (hy : y ∈ cellP δ c) :
    (K - 1 / 2 - δ) ^ 2 ≤ nsq y ∧ nsq y ≤ 2 * (K + 1 / 2 + δ) ^ 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hy
  have c1 := abs_le.mp h1
  have c2 := abs_le.mp h2
  have u1 : y.1 ^ 2 ≤ (K + 1 / 2 + δ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have u2 : y.2 ^ 2 ≤ (K + 1 / 2 + δ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hL : 0 < K - 1 / 2 - δ := by linarith
  refine ⟨?_, by unfold nsq; linarith⟩
  unfold nsq
  rcases he with e | e
  · rcases abs_cases (c.1 : ℝ) with ⟨e', _⟩ | ⟨e', _⟩
    · have : K - 1 / 2 - δ ≤ y.1 := by linarith
      nlinarith [sq_nonneg y.2]
    · have : y.1 ≤ -(K - 1 / 2 - δ) := by linarith
      nlinarith [sq_nonneg y.2]
  · rcases abs_cases (c.2 : ℝ) with ⟨e', _⟩ | ⟨e', _⟩
    · have : K - 1 / 2 - δ ≤ y.2 := by linarith
      nlinarith [sq_nonneg y.1]
    · have : y.2 ≤ -(K - 1 / 2 - δ) := by linarith
      nlinarith [sq_nonneg y.1]

open Classical in
/-- Grid points of the punctured disc that the sampler sends to c. -/
def ncnt (h : ℝ) (N : ℕ) (out : ℤ × ℤ → ℤ × ℤ) (c : ℤ × ℤ) : ℕ :=
  ((box N).filter fun k => 0 < nsq (pt h k) ∧ nsq (pt h k) < 1 ∧ out k = c).card

open Classical in
/-- The sampler's count for a cell lies between the counts of the two squares. -/
theorem ncnt_between {h w : ℝ} (hw : 0 < w) {δ : ℝ} {N : ℕ} {out : ℤ × ℤ → ℤ × ℤ} {c : ℤ × ℤ}
    (hpos : ∀ y ∈ cellP δ c, 0 < nsq y) (hMP : cellM δ c ⊆ cellP δ c)
    (hlo : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellM δ c → out k = c)
    (hhi : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k)) :
    cnt h (box N) (ymap w ⁻¹' cellM δ c) ≤ ncnt h N out c ∧
      ncnt h N out c ≤ cnt h (box N) (ymap w ⁻¹' cellP δ c) := by
  constructor
  · refine Finset.card_le_card fun k hk => ?_
    rw [Finset.mem_filter] at hk ⊢
    have hx : pt h k ∈ ymap w ⁻¹' cellM δ c := hk.2
    rw [pre_eq hw fun y hy => hpos y (hMP hy)] at hx
    exact ⟨hk.1, hx.1, hx.2.1, hlo k hk.1 hx.1 hx.2.1 hx.2.2⟩
  · refine Finset.card_le_card fun k hk => ?_
    rw [Finset.mem_filter] at hk ⊢
    obtain ⟨hb, h0, h1, rfl⟩ := hk
    exact ⟨hb, hhi k hb h0 h1⟩

end

#print axioms disc_cover
#print axioms cell_dev
#print axioms cellP_radii
#print axioms ncnt_between
