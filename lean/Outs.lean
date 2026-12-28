/-
The sampler's counts, for `sampler-distance.md`.

`out_in_box`: a grid point of the punctured disc is sent to a cell of the box of half side M
when 4·w·log N ≤ (M − 1)². `ncnt_sum`: the counts of the cells of a set that holds every
output add up to the number of grid points of the punctured disc. `zero_between`: the count of
the cell 0 lies between the counts of the preimages of the two squares about 0.
-/
import Sums
import Zero

open Set

noncomputable section

theorem out_in_box {h w δ : ℝ} (hh : 0 < h) (hw : 0 < w) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000)
    {N M : ℕ} (hN : (N : ℝ) * h = 1) (hM1 : 1 ≤ M)
    (hM : 4 * w * Real.log N ≤ ((M : ℝ) - 1) ^ 2) {k c : ℤ × ℤ}
    (h0 : 0 < nsq (pt h k)) (h1 : nsq (pt h k) < 1) (hy : ymap w (pt h k) ∈ cellP δ c) :
    c ∈ boxI M := by
  have hNpos : (0 : ℝ) < N := by
    by_contra hn
    have : (N : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg N)
    rw [this, zero_mul] at hN
    exact zero_ne_one hN
  have hhN : h = 1 / N := by field_simp; linarith
  have hD : nsq (pt h k) = h ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
    unfold nsq pt
    ring
  have hint : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
    have hz : 0 < k.1 ^ 2 + k.2 ^ 2 := by
      have hp : (0 : ℝ) < (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        rw [hD] at h0
        by_contra hn
        have : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 = 0 := le_antisymm (not_lt.mp hn) (by positivity)
        rw [this, mul_zero] at h0
        exact lt_irrefl _ h0
      exact_mod_cast hp
    have : 1 ≤ k.1 ^ 2 + k.2 ^ 2 := hz
    exact_mod_cast this
  have hlow : h ^ 2 ≤ nsq (pt h k) := by
    rw [hD]
    nlinarith [sq_nonneg h]
  have e := nsq_of_ymap hw h0 h1
  -- |y|² = −2w·log |x|²
  have hy2 : nsq (ymap w (pt h k)) = -(2 * w) * Real.log (nsq (pt h k)) := by
    have := congrArg Real.log e
    rw [Real.log_exp] at this
    rw [this]
    field_simp
  have hlog : Real.log (h ^ 2) ≤ Real.log (nsq (pt h k)) :=
    Real.log_le_log (by positivity) hlow
  have hlh : Real.log (h ^ 2) = -(2 * Real.log N) := by
    rw [hhN, Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  have hbound : nsq (ymap w (pt h k)) ≤ ((M : ℝ) - 1) ^ 2 := by
    rw [hy2]
    have : -(2 * w) * Real.log (nsq (pt h k)) ≤ -(2 * w) * Real.log (h ^ 2) := by
      nlinarith
    rw [hlh] at this
    linarith
  have hM0 : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  set y := ymap w (pt h k) with hyd
  have s1 : y.1 ^ 2 ≤ ((M : ℝ) - 1) ^ 2 := by unfold nsq at hbound; nlinarith [sq_nonneg y.2]
  have s2 : y.2 ^ 2 ≤ ((M : ℝ) - 1) ^ 2 := by unfold nsq at hbound; nlinarith [sq_nonneg y.1]
  have b1 := abs_le_of_sq_le_sq' s1 hM0
  have b2 := abs_le_of_sq_le_sq' s2 hM0
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hy
  have key : ∀ j : ℤ, (j : ℝ) < (M : ℝ) + 1 → -((M : ℝ) + 1) < j →
      j ∈ Finset.Icc (-(M : ℤ)) M := fun j l1 l2 => by
    have u1 : j < (M : ℤ) + 1 := by exact_mod_cast l1
    have u2 : -((M : ℤ) + 1) < j := by exact_mod_cast l2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact Finset.mem_product.mpr ⟨key _ (by linarith [b1.1]) (by linarith [b1.2]),
    key _ (by linarith [b2.1]) (by linarith [b2.2])⟩

open Classical in
theorem ncnt_sum (h : ℝ) (N : ℕ) (out : ℤ × ℤ → ℤ × ℤ) (T : Finset (ℤ × ℤ))
    (hT : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 → out k ∈ T) :
    ∑ c ∈ T, ncnt h N out c
      = ((box N).filter fun k => 0 < nsq (pt h k) ∧ nsq (pt h k) < 1).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := out) (t := T) fun k hk =>
    hT k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold ncnt
  rw [Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  rw [and_assoc]

theorem cellM_zero (δ : ℝ) : cellM δ 0 = sqr (1 / 2 - δ) := by
  ext y
  simp only [cellM, sqr, mem_prod, mem_Icc, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
  constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem cellP_zero (δ : ℝ) : cellP δ 0 = sqr (1 / 2 + δ) := by
  ext y
  simp only [cellP, sqr, mem_prod, mem_Icc, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
  constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

open Classical in
theorem zero_between {h w δ : ℝ} {N : ℕ} {out : ℤ × ℤ → ℤ × ℤ}
    (hlo : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellM δ 0 → out k = 0)
    (hhi : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k)) :
    cnt h (box N) (pre w (sqr (1 / 2 - δ))) ≤ ncnt h N out 0 ∧
      ncnt h N out 0 ≤ cnt h (box N) (pre w (sqr (1 / 2 + δ))) := by
  unfold cnt ncnt
  constructor
  · refine Finset.card_le_card fun k hk => ?_
    obtain ⟨hkI, ⟨h0, h1⟩, hy⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hkI, h0, h1, hlo k hkI h0 h1 ?_⟩
    rw [cellM_zero]
    exact hy
  · refine Finset.card_le_card fun k hk => ?_
    obtain ⟨hkI, h0, h1, ho⟩ := Finset.mem_filter.mp hk
    have := hhi k hkI h0 h1
    rw [ho, cellP_zero] at this
    exact Finset.mem_filter.mpr ⟨hkI, ⟨h0, h1⟩, this⟩

end

#print axioms out_in_box
#print axioms ncnt_sum
#print axioms zero_between
