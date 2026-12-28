/-
The rounding of the reference code, per coefficient and over the integers.

`(x + mid) / P % (q / P)` is `poly_rshift` with P = 2^ν, and q is not a multiple of P.
-/
import Mathlib

/-- A difference of two roundings, times P, is within 2P of the difference of what was rounded.
`d` is the centred a − b mod q, and `y` is a representative of the difference mod q / P. -/
theorem round_diff (P q mid a b d j : ℤ) (hP : 0 < P)
    (ha0 : 0 ≤ a) (haq : a < q) (hb0 : 0 ≤ b) (hbq : b < q)
    (hd : a - b = d + j * q) (hdq : 2 * |d| ≤ q) :
    ∃ y, (a + mid) / P - (b + mid) / P = y + j * (q / P) ∧ P * |y| ≤ |d| + 2 * P := by
  refine ⟨(a + mid) / P - (b + mid) / P - j * (q / P), by ring, ?_⟩
  have ea := Int.emod_add_mul_ediv (a + mid) P
  have eb := Int.emod_add_mul_ediv (b + mid) P
  have eq := Int.emod_add_mul_ediv q P
  have la := Int.emod_nonneg (a + mid) hP.ne'
  have ua := Int.emod_lt_of_pos (a + mid) hP
  have lb := Int.emod_nonneg (b + mid) hP.ne'
  have ub := Int.emod_lt_of_pos (b + mid) hP
  have lq := Int.emod_nonneg q hP.ne'
  have uq := Int.emod_lt_of_pos q hP
  have hd1 := le_abs_self d
  have hd2 := neg_abs_le d
  have hj1 : j ≤ 1 := by
    by_contra h
    have : 2 * q ≤ j * q := by nlinarith
    linarith
  have hj2 : -1 ≤ j := by
    by_contra h
    have : j * q ≤ -2 * q := by nlinarith
    linarith
  rw [← abs_of_pos hP, ← abs_mul, abs_of_pos hP, abs_le]
  have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl | rfl <;> constructor <;> nlinarith

/-- 2^ν times the rounded key is the key up to 3P/2 mod q. -/
theorem round_back (P q mid t : ℤ) (hP : 0 < P) (hmid : 2 * mid = P) (hq : 2 * P ≤ q)
    (ht0 : 0 ≤ t) (htq : t < q) :
    ∃ δ k, t - P * ((t + mid) / P % (q / P)) = δ + k * q ∧ 2 * |δ| ≤ 3 * P := by
  have et := Int.emod_add_mul_ediv (t + mid) P
  have eq := Int.emod_add_mul_ediv q P
  have lt := Int.emod_nonneg (t + mid) hP.ne'
  have ut := Int.emod_lt_of_pos (t + mid) hP
  have lq := Int.emod_nonneg q hP.ne'
  have uq := Int.emod_lt_of_pos q hP
  have hq' : 2 ≤ q / P := by
    by_contra h
    have : q / P ≤ 1 := by omega
    nlinarith
  have hr0 : 0 ≤ (t + mid) / P := Int.ediv_nonneg (by omega) hP.le
  by_cases hr : (t + mid) / P < q / P
  · refine ⟨t - P * ((t + mid) / P), 0, ?_, ?_⟩
    · rw [Int.emod_eq_of_lt hr0 hr]; ring
    · have : (2 : ℤ) * |t - P * ((t + mid) / P)| = |2 * (t - P * ((t + mid) / P))| := by
        rw [abs_mul]; simp
      rw [this, abs_le]; constructor <;> nlinarith
  · have hr2 : (t + mid) / P < q / P + 2 := by
      by_contra h
      have : q / P + 2 ≤ (t + mid) / P := by omega
      nlinarith
    have hmod : (t + mid) / P % (q / P) = (t + mid) / P - q / P := by
      rw [Int.emod_eq_sub_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    refine ⟨t - P * ((t + mid) / P) + P * (q / P) - q, 1, ?_, ?_⟩
    · rw [hmod]; ring
    · have : (2 : ℤ) * |t - P * ((t + mid) / P) + P * (q / P) - q|
          = |2 * (t - P * ((t + mid) / P) + P * (q / P) - q)| := by rw [abs_mul]; simp
      rw [this, abs_le]; constructor <;> nlinarith

/-- Coefficients each within K of another's give an ℓ2 norm within K·√n. -/
theorem l2_lift {n : ℕ} (x d : Fin n → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i, |x i| ≤ |d i| + K) :
    Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt (∑ i, d i ^ 2) + K * Real.sqrt n := by
  set S := ∑ i, d i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (∑ i, |d i|) ≤ Real.sqrt S * Real.sqrt n := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |d i|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have h0 : 0 ≤ ∑ i, |d i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [← Real.sqrt_mul hS]
    exact Real.le_sqrt_of_sq_le (by simpa using h1)
  have hx : ∑ i, x i ^ 2 ≤ S + 2 * K * (∑ i, |d i|) + n * K ^ 2 := by
    have : ∀ i, x i ^ 2 ≤ d i ^ 2 + 2 * K * |d i| + K ^ 2 := by
      intro i
      have := h i
      have h2 : |x i| ^ 2 ≤ (|d i| + K) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at h2
      nlinarith [sq_abs (d i)]
    calc ∑ i, x i ^ 2 ≤ ∑ i, (d i ^ 2 + 2 * K * |d i| + K ^ 2) := Finset.sum_le_sum fun i _ => this i
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, S]
  have hn := Real.sqrt_nonneg (n : ℝ)
  have hs := Real.sqrt_nonneg S
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have e1 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
  have e2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  nlinarith [mul_nonneg hK hn, mul_nonneg hK (mul_nonneg hs hn)]

/-- A challenge that is a sum of τ maps, none of which lengthens a vector, lengthens by at most τ. -/
theorem chal_norm {R M ι : Type*} [Ring R] [SeminormedAddCommGroup M] [Module R M]
    (s : Finset ι) (u : ι → R) (x : M) (hu : ∀ i ∈ s, ‖u i • x‖ ≤ ‖x‖) :
    ‖(∑ i ∈ s, u i) • x‖ ≤ s.card * ‖x‖ := by
  rw [Finset.sum_smul]
  calc ‖∑ i ∈ s, u i • x‖ ≤ ∑ i ∈ s, ‖u i • x‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, ‖x‖ := Finset.sum_le_sum hu
    _ = s.card * ‖x‖ := by simp

/-- The centred representative is the shortest: c with 2|c| ≤ m is no longer than any y ≡ c mod m. -/
theorem centred_min (m c y k : ℤ) (hc : 2 * |c| ≤ m) (hy : c = y + k * m) : |c| ≤ |y| := by
  have hm : 0 ≤ m := by have := abs_nonneg c; linarith
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have : k * m ≤ -m := by nlinarith
    have h1 := le_abs_self y
    have h2 := neg_abs_le c
    linarith
  · simp [hy]
  · have : m ≤ k * m := by nlinarith
    have h1 := neg_abs_le y
    have h2 := le_abs_self c
    linarith

/-- So the centred absolute value mod m obeys the triangle inequality. -/
theorem centred_add (m a b c ca cb ka kb kc : ℤ) (hc : 2 * |c| ≤ m)
    (ha : ca = a + ka * m) (hb : cb = b + kb * m) (hab : c = a + b + kc * m) :
    |c| ≤ |ca| + |cb| :=
  (centred_min m c (ca + cb) (kc - ka - kb) hc (by rw [hab, ha, hb]; ring)).trans (abs_add_le _ _)

/-- `round_back` with the remainder of q kept: the error is at most P/2 + q mod P. -/
theorem round_back_tight (P q mid t : ℤ) (hP : 0 < P) (hmid : 2 * mid = P) (hq : 2 * P ≤ q)
    (ht0 : 0 ≤ t) (htq : t < q) :
    ∃ δ k, t - P * ((t + mid) / P % (q / P)) = δ + k * q ∧ |δ| ≤ mid + q % P := by
  have et := Int.emod_add_mul_ediv (t + mid) P
  have eq := Int.emod_add_mul_ediv q P
  have lt := Int.emod_nonneg (t + mid) hP.ne'
  have ut := Int.emod_lt_of_pos (t + mid) hP
  have lq := Int.emod_nonneg q hP.ne'
  have uq := Int.emod_lt_of_pos q hP
  have hq' : 2 ≤ q / P := by
    by_contra h
    have : q / P ≤ 1 := by omega
    nlinarith
  have hr0 : 0 ≤ (t + mid) / P := Int.ediv_nonneg (by omega) hP.le
  by_cases hr : (t + mid) / P < q / P
  · refine ⟨t - P * ((t + mid) / P), 0, ?_, ?_⟩
    · rw [Int.emod_eq_of_lt hr0 hr]; ring
    · rw [abs_le]; constructor <;> nlinarith
  · have hr2 : (t + mid) / P < q / P + 2 := by
      by_contra h
      have : q / P + 2 ≤ (t + mid) / P := by omega
      nlinarith
    have hmod : (t + mid) / P % (q / P) = (t + mid) / P - q / P := by
      rw [Int.emod_eq_sub_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    refine ⟨t - P * ((t + mid) / P) + P * (q / P) - q, 1, ?_, ?_⟩
    · rw [hmod]; ring
    · rw [abs_le]; constructor <;> nlinarith

/-- A commitment rebuilt from a rounding and a hint, scaled back, is the rounded value plus
P times the centred hint, up to P/2 + 2·(q mod P). `hv` is the hint in [0, q/P) and `hc` its
centred value. -/
theorem up_round (P q mid x hv hc e : ℤ) (hP : 0 < P) (hmid : 2 * mid = P) (hq : 2 * P ≤ q)
    (hx0 : 0 ≤ x) (hxq : x < q) (hv0 : 0 ≤ hv) (hvq : hv < q / P)
    (hhc : hv = hc + e * (q / P)) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ∃ r k, P * (((x + mid) / P % (q / P) + hv) % (q / P)) - x = r + k * q
      ∧ |r| ≤ P * |hc| + mid + 2 * (q % P) := by
  have ex := Int.emod_add_mul_ediv (x + mid) P
  have eq := Int.emod_add_mul_ediv q P
  have lx := Int.emod_nonneg (x + mid) hP.ne'
  have ux := Int.emod_lt_of_pos (x + mid) hP
  have lq := Int.emod_nonneg q hP.ne'
  have uq := Int.emod_lt_of_pos q hP
  have hq' : 2 ≤ q / P := by
    by_contra h
    have : q / P ≤ 1 := by omega
    nlinarith
  have hq'0 : 0 < q / P := by omega
  have hr0 : 0 ≤ (x + mid) / P := Int.ediv_nonneg (by omega) hP.le
  have hr2 : (x + mid) / P < q / P + 2 := by
    by_contra h
    have : q / P + 2 ≤ (x + mid) / P := by omega
    nlinarith
  -- the first reduction takes off e1·q' and the second e2·q'
  obtain ⟨e1, he1a, he1b, ha⟩ : ∃ e1 : ℤ, 0 ≤ e1 ∧ e1 ≤ 1 ∧
      (x + mid) / P % (q / P) = (x + mid) / P - e1 * (q / P) := by
    by_cases hr : (x + mid) / P < q / P
    · exact ⟨0, le_rfl, by norm_num, by rw [Int.emod_eq_of_lt hr0 hr]; ring⟩
    · exact ⟨1, by norm_num, le_rfl, by
        rw [Int.emod_eq_sub_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]; ring⟩
  have la := Int.emod_nonneg ((x + mid) / P) hq'0.ne'
  have ua := Int.emod_lt_of_pos ((x + mid) / P) hq'0
  obtain ⟨e2, he2a, he2b, hs⟩ : ∃ e2 : ℤ, 0 ≤ e2 ∧ e2 ≤ 1 ∧
      ((x + mid) / P % (q / P) + hv) % (q / P) = (x + mid) / P % (q / P) + hv - e2 * (q / P) := by
    by_cases hr : (x + mid) / P % (q / P) + hv < q / P
    · exact ⟨0, le_rfl, by norm_num, by rw [Int.emod_eq_of_lt (by omega) hr]; ring⟩
    · exact ⟨1, by norm_num, le_rfl, by
        rw [Int.emod_eq_sub_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]; ring⟩
  refine ⟨mid - (x + mid) % P + P * hc - (e - e1 - e2) * (q % P), e - e1 - e2, ?_, ?_⟩
  · rw [hs, ha, hhc]
    have : P * (q / P) = q - q % P := by linarith
    linear_combination ex + (e - e1 - e2) * this
  · have h1 := le_abs_self (P * hc)
    have h2 := neg_abs_le (P * hc)
    rw [abs_mul, abs_of_pos hP] at h1 h2
    have hE1 : e1 = 0 ∨ e1 = 1 := by omega
    have hE2 : e2 = 0 ∨ e2 = 1 := by omega
    have hE : e = 0 ∨ e = 1 := by omega
    rw [abs_le]
    rcases hE1 with rfl | rfl <;> rcases hE2 with rfl | rfl <;> rcases hE with rfl | rfl <;>
      constructor <;> nlinarith

#print axioms round_back_tight
#print axioms up_round
#print axioms centred_min
#print axioms round_diff
#print axioms round_back
#print axioms l2_lift
#print axioms chal_norm
