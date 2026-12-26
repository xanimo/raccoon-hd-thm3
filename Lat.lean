/-
The lattice sum of `sampler-distance.md`.

`Hn M` is 1 + 1/2 + ... + 1/M. `lat_sum`: the sum of 1/(c₁² + c₂²) over the nonzero integer
points with both coordinates in [−M, M] is at most 4·Hn M + 2·(Hn M)², from
1/(c₁² + c₂²) ≤ 1/(2·|c₁|·|c₂|) off the axes and 1/c² ≤ 1/|c| on them. `Hn_le`: Hn M is at
most 1 + ln M.
-/
import Mathlib

open Finset

noncomputable section

def Hn (M : ℕ) : ℝ := ∑ i ∈ range M, 1 / ((i : ℝ) + 1)

def uu (j : ℤ) : ℝ := if j = 0 then 0 else 1 / |(j : ℝ)|

def zz (j : ℤ) : ℝ := if j = 0 then 1 else 0

theorem uu_nonneg (j : ℤ) : 0 ≤ uu j := by
  unfold uu
  split_ifs
  · exact le_refl _
  · positivity

theorem zz_nonneg (j : ℤ) : 0 ≤ zz j := by
  unfold zz
  split_ifs <;> norm_num

theorem Hn_nonneg (M : ℕ) : 0 ≤ Hn M := sum_nonneg fun i _ => by positivity

theorem sum_zz (M : ℕ) : ∑ j ∈ Icc (-(M : ℤ)) M, zz j = 1 := by
  unfold zz
  rw [sum_ite_eq']
  simp

theorem sum_uu (M : ℕ) : ∑ j ∈ Icc (-(M : ℤ)) M, uu j = 2 * Hn M := by
  induction M with
  | zero => simp [uu, Hn]
  | succ M ih =>
    have e : Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)
        = insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Icc (-(M : ℤ)) M)) := by
      ext j
      simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have n1 : (-((M : ℤ) + 1)) ∉ Icc (-(M : ℤ)) M := by
      simp only [mem_Icc]
      omega
    have n2 : ((M : ℤ) + 1) ∉ insert (-((M : ℤ) + 1)) (Icc (-(M : ℤ)) M) := by
      simp only [mem_insert, mem_Icc]
      omega
    have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have u1 : uu ((M : ℤ) + 1) = 1 / ((M : ℝ) + 1) := by
      unfold uu
      rw [if_neg (by omega)]
      push_cast
      rw [abs_of_pos hp]
    have u2 : uu (-((M : ℤ) + 1)) = 1 / ((M : ℝ) + 1) := by
      unfold uu
      rw [if_neg (by omega)]
      push_cast
      rw [abs_neg, abs_of_pos hp]
    rw [e, sum_insert n2, sum_insert n1, ih, u1, u2]
    unfold Hn
    rw [sum_range_succ]
    ring

theorem lat_point (c : ℤ × ℤ) (hc : c ≠ 0) :
    1 / ((c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2)
      ≤ zz c.1 * uu c.2 + uu c.1 * zz c.2 + uu c.1 * uu c.2 / 2 := by
  have one : ∀ j : ℤ, j ≠ 0 → (1 : ℝ) ≤ |(j : ℝ)| := fun j hj => by
    have := Int.one_le_abs hj
    exact_mod_cast this
  by_cases h1 : c.1 = 0
  · have h2 : c.2 ≠ 0 := fun h => hc (Prod.ext h1 h)
    have a2 := one c.2 h2
    simp only [zz, uu, h1, h2, ↓reduceIte, Int.cast_zero]
    have : (0 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 = |(c.2 : ℝ)| ^ 2 := by rw [sq_abs]; ring
    rw [this]
    have hle : 1 / |(c.2 : ℝ)| ^ 2 ≤ 1 / |(c.2 : ℝ)| :=
      one_div_le_one_div_of_le (by linarith) (by nlinarith)
    linarith
  · by_cases h2 : c.2 = 0
    · have a1 := one c.1 h1
      simp only [zz, uu, h1, h2, ↓reduceIte, Int.cast_zero]
      have : (c.1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = |(c.1 : ℝ)| ^ 2 := by rw [sq_abs]; ring
      rw [this]
      have hle : 1 / |(c.1 : ℝ)| ^ 2 ≤ 1 / |(c.1 : ℝ)| :=
        one_div_le_one_div_of_le (by linarith) (by nlinarith)
      linarith
    · have a1 := one c.1 h1
      have a2 := one c.2 h2
      simp only [zz, uu, h1, h2, ↓reduceIte]
      have e : (c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 = |(c.1 : ℝ)| ^ 2 + |(c.2 : ℝ)| ^ 2 := by
        rw [sq_abs, sq_abs]
      have hge : 2 * (|(c.1 : ℝ)| * |(c.2 : ℝ)|) ≤ (c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 := by
        rw [e]
        nlinarith [sq_nonneg (|(c.1 : ℝ)| - |(c.2 : ℝ)|)]
      have hpos : 0 < 2 * (|(c.1 : ℝ)| * |(c.2 : ℝ)|) := by positivity
      have hle := one_div_le_one_div_of_le hpos hge
      have e2 : 0 * (1 / |(c.2 : ℝ)|) + 1 / |(c.1 : ℝ)| * 0
            + 1 / |(c.1 : ℝ)| * (1 / |(c.2 : ℝ)|) / 2
          = 1 / (2 * (|(c.1 : ℝ)| * |(c.2 : ℝ)|)) := by
        field_simp
        ring
      rw [e2]
      exact hle

theorem sum_prod_mul (s t : Finset ℤ) (f g : ℤ → ℝ) :
    ∑ x ∈ s ×ˢ t, f x.1 * g x.2 = (∑ i ∈ s, f i) * ∑ j ∈ t, g j := by
  rw [sum_product, sum_mul_sum]

/-- The lattice sum. -/
theorem lat_sum (M : ℕ) :
    ∑ c ∈ (Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M).filter (fun c : ℤ × ℤ => c ≠ 0),
        1 / ((c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2)
      ≤ 4 * Hn M + 2 * Hn M ^ 2 := by
  have hnn : ∀ c : ℤ × ℤ, 0 ≤ zz c.1 * uu c.2 + uu c.1 * zz c.2 + uu c.1 * uu c.2 / 2 :=
    fun c => by
      have := uu_nonneg c.1
      have := uu_nonneg c.2
      have := zz_nonneg c.1
      have := zz_nonneg c.2
      positivity
  calc ∑ c ∈ (Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M).filter (fun c : ℤ × ℤ => c ≠ 0),
        1 / ((c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2)
      ≤ ∑ c ∈ (Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M).filter (fun c : ℤ × ℤ => c ≠ 0),
          (zz c.1 * uu c.2 + uu c.1 * zz c.2 + uu c.1 * uu c.2 / 2) :=
        sum_le_sum fun c hc => lat_point c (mem_filter.mp hc).2
    _ ≤ ∑ c ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M,
          (zz c.1 * uu c.2 + uu c.1 * zz c.2 + uu c.1 * uu c.2 / 2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hnn c
    _ = 4 * Hn M + 2 * Hn M ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_div, sum_prod_mul, sum_prod_mul,
          sum_prod_mul, sum_zz, sum_uu]
        ring

theorem Hn_le (M : ℕ) : Hn M ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  have e : ((harmonic M : ℚ) : ℝ) = Hn M := by
    unfold harmonic Hn
    push_cast
    exact sum_congr rfl fun i _ => by rw [one_div]
  rwa [e] at h

end

#print axioms lat_sum
#print axioms Hn_le
