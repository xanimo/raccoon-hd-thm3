/-
The numbers of `sampler-distance.md` for 4095 ≤ w and a box of half side M with M² ≤ 400·w.

`V_le_two`: exp((b² − a²)/(2w)) ≤ 2 on every cell of the box. `Hn_N` and `Hn_M`: the harmonic
sums are at most 90 for N = 2^127 and 38 for M ≤ 2^53. `tail_small`: exp(−361/2) ≤ 2^-254.
-/
import Sums

noncomputable section

theorem exp_069 : Real.exp (69 / 100) ≤ 2 := by
  have h := Real.log_two_gt_d9
  calc Real.exp (69 / 100) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

theorem V_le_two {M : ℕ} {w δ : ℝ} (hw : 4095 ≤ w) (hM : (M : ℝ) ^ 2 ≤ 400 * w)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {c : ℤ × ℤ} (hc : c ∈ boxI M) :
    Real.exp ((bb2 δ c - aa2 δ c) / (2 * w)) ≤ 2 := by
  obtain ⟨m1, m2⟩ := boxI_abs hc
  have d := bb_sub_aa hδ0 c m1 m2
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hlin : (M : ℝ) ≤ (400 * w + 1280 ^ 2) / 2560 := by
    nlinarith [sq_nonneg ((M : ℝ) - 1280)]
  have h1 : 8 * (1 / 2 + δ) * M ≤ 4008 / 1000 * M := by nlinarith
  have h2 : 2 * (1 / 2 + δ) ^ 2 ≤ 51 / 100 := by nlinarith
  have hd : bb2 δ c - aa2 δ c ≤ 69 / 100 * (2 * w) := by linarith
  refine le_trans (Real.exp_le_exp.mpr ?_) exp_069
  rw [div_le_iff₀ (by linarith)]
  exact hd

theorem Hn_N : Hn (2 ^ 127) ≤ 90 := by
  have h := Hn_le (2 ^ 127)
  have e : Real.log ((2 ^ 127 : ℕ) : ℝ) = 127 * Real.log 2 := by
    have c : ((2 ^ 127 : ℕ) : ℝ) = (2 : ℝ) ^ 127 := by norm_num
    rw [c, Real.log_pow]
    norm_num
  rw [e] at h
  have := Real.log_two_lt_d9
  linarith

theorem Hn_M {M : ℕ} (hM : M ≤ 2 ^ 53) : Hn M ≤ 38 := by
  have h := Hn_le M
  have hl : Real.log (M : ℝ) ≤ 53 * Real.log 2 := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      have := Real.log_two_gt_d9
      linarith
    · have hc : (M : ℝ) ≤ (2 : ℝ) ^ 53 := by exact_mod_cast hM
      have := Real.log_le_log (by exact_mod_cast h0) hc
      rwa [Real.log_pow, Nat.cast_ofNat] at this
  have := Real.log_two_lt_d9
  linarith

theorem tail_small : Real.exp (-(361 / 2)) ≤ (1 / 2 : ℝ) ^ 254 := by
  have e : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [← e, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have := Real.log_two_lt_d9
  push_cast
  linarith

end

#print axioms V_le_two
#print axioms Hn_N
#print axioms Hn_M
#print axioms tail_small
