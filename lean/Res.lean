/-
The ideal weight of the pairs whose coordinates are held to given sets, for μ of `hd_all`.

`far_weight`: the cells outside the box of half side H weigh at most 4·exp(−H²/2w)/π.
`res_weight`: pairs of the box of half side M with p1 on the first coordinate and p2 on the
second, where p1 and p2 hold for at most n1 and n2 integers of [−H, H], weigh at most
n1·n2/(2πw) + 4·exp(−H²/2w)/π. `res_count`: when 2H + 1 ≤ q the integers u of [−H, H] with
s + u in a set U of residues are at most |U|. `rnd1_fibre`: at most 2P residues round to r.
-/
import Dens
import GridDraw
import Concrete

open MeasureTheory Set Finset

theorem Qid_nonneg (w : ℝ) (c : ℤ × ℤ) : 0 ≤ Qid w c :=
  div_nonneg ENNReal.toReal_nonneg Real.pi_pos.le

theorem far_nsq {H : ℕ} {y : ℝ × ℝ} (hy : ∀ c ∈ boxI H, y ∉ cell c) : (H : ℝ) ^ 2 ≤ nsq y := by
  obtain ⟨c, hc⟩ := cell_of y
  have hcH : c ∉ boxI H := fun h => hy c h hc
  simp only [cell, Set.mem_prod, Set.mem_Ico] at hc
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hc
  simp only [boxI, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hcH
  have key : (H : ℝ) ≤ |y.1| ∨ (H : ℝ) ≤ |y.2| := by
    rcases hcH with (h | h) | (h | h)
    · left
      have : (c.1 : ℝ) ≤ -(H : ℝ) - 1 := by
        have : c.1 ≤ -(H : ℤ) - 1 := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) H])]
      linarith
    · left
      have : (H : ℝ) + 1 ≤ c.1 := by
        have : (H : ℤ) + 1 ≤ c.1 := by omega
        exact_mod_cast this
      exact le_trans (by linarith) (le_abs_self _)
    · right
      have : (c.2 : ℝ) ≤ -(H : ℝ) - 1 := by
        have : c.2 ≤ -(H : ℤ) - 1 := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) H])]
      linarith
    · right
      have : (H : ℝ) + 1 ≤ c.2 := by
        have : (H : ℤ) + 1 ≤ c.2 := by omega
        exact_mod_cast this
      exact le_trans (by linarith) (le_abs_self _)
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  unfold nsq
  rcases key with h | h
  · have := pow_le_pow_left₀ hH h 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg y.2]
  · have := pow_le_pow_left₀ hH h 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg y.1]

theorem far_weight {w : ℝ} (hw : 0 < w) (H M : ℕ) :
    ∑ c ∈ boxI M \ boxI H, Qid w c ≤ 4 * Real.exp (-(H : ℝ) ^ 2 / (2 * w)) / Real.pi := by
  have hr := rest_small hw (boxI H) (ρ := Real.exp (-(H : ℝ) ^ 2 / (4 * w)))
    (Real.exp_pos _).le (by
      intro y hy
      rw [← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have h1 := far_nsq hy
      have e : ((2 : ℕ) : ℝ) * (-(H : ℝ) ^ 2 / (4 * w)) = -(H : ℝ) ^ 2 / (2 * w) := by
        field_simp
        ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith)
  have e2 : Real.exp (-(H : ℝ) ^ 2 / (4 * w)) ^ 2 = Real.exp (-(H : ℝ) ^ 2 / (2 * w)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
    ring
  rw [e2] at hr
  have hs := pre_sum_le w ((boxI M \ boxI H) ∪ boxI H)
  rw [Finset.sum_union Finset.sdiff_disjoint] at hs
  have : ∑ c ∈ boxI M \ boxI H, Qid w c
      = (∑ c ∈ boxI M \ boxI H, (volume (pre w (cell c))).toReal) / Real.pi := by
    simp only [Qid, Finset.sum_div]
  rw [this]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  linarith

open Classical in
theorem res_weight {w : ℝ} (hw : 0 < w) (H M n1 n2 : ℕ) (p1 p2 : ℤ → Prop)
    (h1 : ((Finset.Icc (-(H : ℤ)) H).filter p1).card ≤ n1)
    (h2 : ((Finset.Icc (-(H : ℤ)) H).filter p2).card ≤ n2) :
    ∑ c ∈ (boxI M).filter (fun c => p1 c.1 ∧ p2 c.2), Qid w c
      ≤ n1 * n2 / (2 * Real.pi * w) + 4 * Real.exp (-(H : ℝ) ^ 2 / (2 * w)) / Real.pi := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun c => c ∈ boxI H)]
  apply add_le_add
  · have hsub : ((boxI M).filter (fun c => p1 c.1 ∧ p2 c.2)).filter (fun c => c ∈ boxI H)
        ⊆ (Finset.Icc (-(H : ℤ)) H).filter p1 ×ˢ (Finset.Icc (-(H : ℤ)) H).filter p2 := by
      intro c hc
      simp only [Finset.mem_filter, boxI, Finset.mem_product] at hc ⊢
      exact ⟨⟨hc.2.1, hc.1.2.1⟩, ⟨hc.2.2, hc.1.2.2⟩⟩
    have hcard : (((boxI M).filter (fun c => p1 c.1 ∧ p2 c.2)).filter
        (fun c => c ∈ boxI H)).card ≤ n1 * n2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_product _ _).trans_le
        (Nat.mul_le_mul h1 h2))
    have hle := Finset.sum_le_card_nsmul (((boxI M).filter (fun c => p1 c.1 ∧ p2 c.2)).filter
      (fun c => c ∈ boxI H)) (fun c => Qid w c) (1 / (2 * Real.pi * w))
      (fun c _ => Qid_le hw c)
    refine hle.trans ?_
    rw [nsmul_eq_mul, mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard
  · refine le_trans ?_ (far_weight hw H M)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hc ⊢
      exact ⟨hc.1.1, hc.2⟩
    · intro c _ _
      exact Qid_nonneg w c

open Classical in
theorem res_count {q : ℕ} (H : ℕ) (hq : 2 * H + 1 ≤ q) (s : ZMod q) (U : Finset (ZMod q)) :
    ((Finset.Icc (-(H : ℤ)) H).filter (fun u : ℤ => s + (u : ZMod q) ∈ U)).card ≤ U.card := by
  apply Finset.card_le_card_of_injOn (fun u : ℤ => s + (u : ZMod q))
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · intro u hu u' hu' h
    have hu1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
    have hu2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu').1
    have h' : (u : ZMod q) = (u' : ZMod q) := add_left_cancel h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h'
    have : u' - u = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd
      rw [abs_lt]
      constructor <;> omega
    omega

open Classical in
theorem rnd1_fibre (q P mid : ℕ) [NeZero q] (hP : 0 < P) (hmid : mid ≤ P) (hq : 2 * P ≤ q)
    (r : ZMod (q / P)) :
    (Finset.univ.filter (fun x : ZMod q => rnd1 q P mid x = r)).card ≤ 2 * P := by
  have hQ : 2 ≤ q / P := (Nat.le_div_iff_mul_le hP).mpr hq
  have : NeZero (q / P) := ⟨by omega⟩
  have hc : (Finset.Ico (r.val * P) (r.val * P + P)
      ∪ Finset.Ico ((r.val + q / P) * P) ((r.val + q / P) * P + P)).card ≤ 2 * P := by
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Nat.card_Ico]
    omega
  refine le_trans ?_ hc
  apply Finset.card_le_card_of_injOn (fun x : ZMod q => x.val + mid)
  · intro x hx
    have hx' : rnd1 q P mid x = r := (Finset.mem_filter.mp hx).2
    unfold rnd1 at hx'
    set n := (x.val + mid) / P with hn
    have hv : n % (q / P) = r.val := by rw [← hx', ZMod.val_natCast]
    have hlt : n < 2 * (q / P) := by
      have h1 : x.val < q := ZMod.val_lt x
      have h2 : q < P * (q / P + 1) := Nat.lt_mul_div_succ q hP
      have h3 : x.val + mid < P * (q / P + 2) := by nlinarith
      have h4 : n < q / P + 2 := by
        rw [hn]
        exact (Nat.div_lt_iff_lt_mul hP).mpr (by nlinarith)
      omega
    have hrv : r.val < q / P := ZMod.val_lt r
    have hcase : n = r.val ∨ n = r.val + q / P := by
      have := Nat.div_add_mod n (q / P)
      have hd : n / (q / P) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      rcases Nat.lt_succ_iff.mp hd with hd'
      interval_cases h : n / (q / P)
      · left
        rw [mul_zero, zero_add] at this
        rw [← hv, this]
      · right
        rw [mul_one] at this
        rw [← hv]
        linarith
    have hlo : n * P ≤ x.val + mid := Nat.div_mul_le_self _ _
    have hhi : x.val + mid < n * P + P := by
      have := Nat.lt_div_mul_add (a := x.val + mid) hP
      rw [← hn] at this
      linarith
    simp only [Finset.coe_union, Finset.coe_Ico, Set.mem_union, Set.mem_Ico]
    rcases hcase with h | h
    · left; rw [← h]; exact ⟨hlo, hhi⟩
    · right; rw [← h]; exact ⟨hlo, hhi⟩
  · intro x _ x' _ h
    have : x.val = x'.val := by simpa using h
    exact ZMod.val_injective q this
