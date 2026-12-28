/-
The bound for one pair of `sampler-distance.md`, for the sampler's own counts.

`pair_bound`: for h = 2^-127, 4095 ≤ w ≤ 2^96 and 0 < δ ≤ h there is a box T that holds every
output, with Σ_T P = 1, Q > 0 on T, Σ_T Q ≤ 1 and Σ_T P²/Q ≤ 1 + 2^35·w·h². `signer_grid`
puts it into `signer_distance` for w ≤ 2^41.
-/
import Join
import Num
import Big

open MeasureTheory Set

noncomputable section

open Classical in
theorem disc_card {h : ℝ} (hh : 0 < h) {N : ℕ} (hN1 : 1 ≤ N) :
    ((box N).filter fun k : ℤ × ℤ =>
      ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ {x : ℝ × ℝ | nsq x < 1}).card = nDisc h N + 1 := by
  set S := (box N).filter fun k : ℤ × ℤ =>
    ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ {x : ℝ × ℝ | nsq x < 1} with hS
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun k : ℤ × ℤ => 0 < nsq (pt h k))
  have e1 : (S.filter fun k : ℤ × ℤ => 0 < nsq (pt h k)).card = nDisc h N := by
    unfold nDisc
    rw [hS, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun k _ => ?_
    exact and_comm
  have e2 : (S.filter fun k : ℤ × ℤ => ¬ 0 < nsq (pt h k)) = {0} := by
    ext k
    rw [Finset.mem_filter, Finset.mem_singleton, hS, Finset.mem_filter]
    constructor
    · rintro ⟨-, hn⟩
      have hD : nsq (pt h k) = h ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
        unfold nsq pt
        ring
      rw [hD] at hn
      have hz : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≤ 0 := by
        by_contra hc
        exact hn (mul_pos (by positivity) (not_le.mp hc))
      have z1 : (k.1 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      have z2 : (k.2 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      exact Prod.ext (by exact_mod_cast z1) (by exact_mod_cast z2)
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [box, Finset.mem_product, Finset.mem_Ico, Prod.fst_zero, Prod.snd_zero]
        omega
      · simp [nsq]
      · simp [nsq, pt]
  rw [e1, e2, Finset.card_singleton] at hsplit
  exact hsplit.symm

theorem eps_exists {h : ℝ} (hh : 0 < h) (hh6 : h ≤ 1 / 1000000) {N : ℕ}
    (hN : (N : ℝ) * h = 1) :
    ∃ ε : ℝ, (nDisc h N : ℝ) * h ^ 2 = Real.pi * (1 + ε) ∧ |ε| ≤ 11 * h := by
  classical
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  have hNpos : (0 : ℝ) < N := by
    by_contra hn
    have : (N : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg N)
    rw [this, zero_mul] at hN
    exact zero_ne_one hN
  have hN1 : 1 ≤ N := by exact_mod_cast hNpos
  have hnh : (1 - -1 : ℝ) / ((2 * N : ℕ) : ℝ) ≤ h := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have dc := disc_count hh (n := 2 * N) (by omega) hnh (box N) (disc_cover hh hN)
  rw [disc_card hh hN1] at dc
  push_cast at dc
  have e : h ^ 2 * (16 * (2 * (N : ℝ)) + 1) = 32 * h + h ^ 2 := by
    have : h ^ 2 * (16 * (2 * (N : ℝ)) + 1) = 32 * h * ((N : ℝ) * h) + h ^ 2 := by ring
    rw [this, hN]
    ring
  rw [e] at dc
  have hsq : h ^ 2 ≤ h / 1000000 := by nlinarith
  obtain ⟨d1, d2⟩ := abs_le.mp dc
  refine ⟨((nDisc h N : ℝ) * h ^ 2 - Real.pi) / Real.pi, by field_simp; ring, ?_⟩
  rw [abs_div, abs_of_pos hpi0, div_le_iff₀ hpi0]
  have : |(nDisc h N : ℝ) * h ^ 2 - Real.pi| ≤ 33 * h := by
    rw [abs_le]
    constructor <;> nlinarith
  nlinarith

/-- The lipschitz bound for the cell 0 with 11/h pieces a side. -/
theorem zero_pieces {h w δ : ℝ} (hh : 0 < h) (hw : 4095 ≤ w) (hδ0 : 0 < δ)
    (hδ6 : δ ≤ 1 / 1000000) {N : ℕ} (hN : (N : ℝ) * h = 1) :
    phi w ((1 / 2 - δ) ^ 2)
      * (1 + (1 + 2 * δ) ^ 2 / (2 * w) + (1 + 2 * δ) ^ 2 / (1 / 2 - δ) ^ 2)
      * ((1 + 2 * δ) / ((11 * N : ℕ) : ℝ)) ≤ h := by
  have hw0 : 0 < w := by linarith
  have ha : 0 < 1 / 2 - δ := by linarith
  have hNpos : (0 : ℝ) < N := by
    by_contra hn
    have : (N : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg N)
    rw [this, zero_mul] at hN
    exact zero_ne_one hN
  have hphi : phi w ((1 / 2 - δ) ^ 2) ≤ 201 / 100 := by
    unfold phi
    rw [Real.sqrt_sq ha.le, div_le_iff₀ ha]
    have : Real.exp (-(1 / 2 - δ) ^ 2 / (4 * w)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    linarith
  have hphi0 : 0 ≤ phi w ((1 / 2 - δ) ^ 2) := (phi_pos w (by positivity)).le
  have hb : (1 + 2 * δ) ^ 2 ≤ 1001 / 1000 := by nlinarith
  have k1 : (1 + 2 * δ) ^ 2 / (2 * w) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have k2 : (1 + 2 * δ) ^ 2 / (1 / 2 - δ) ^ 2 ≤ 405 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hK : 1 + (1 + 2 * δ) ^ 2 / (2 * w) + (1 + 2 * δ) ^ 2 / (1 / 2 - δ) ^ 2 ≤ 5051 / 1000 := by
    linarith
  have hK0 : 0 ≤ 1 + (1 + 2 * δ) ^ 2 / (2 * w) + (1 + 2 * δ) ^ 2 / (1 / 2 - δ) ^ 2 := by
    positivity
  have hl : (1 + 2 * δ) / ((11 * N : ℕ) : ℝ) ≤ 1001 / 1000 * h / 11 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have : 1001 / 1000 * h / 11 * (11 * (N : ℝ)) = 1001 / 1000 * ((N : ℝ) * h) := by ring
    rw [this, hN]
    linarith
  have hl0 : 0 ≤ (1 + 2 * δ) / ((11 * N : ℕ) : ℝ) := by positivity
  calc phi w ((1 / 2 - δ) ^ 2)
        * (1 + (1 + 2 * δ) ^ 2 / (2 * w) + (1 + 2 * δ) ^ 2 / (1 / 2 - δ) ^ 2)
        * ((1 + 2 * δ) / ((11 * N : ℕ) : ℝ))
      ≤ 201 / 100 * (5051 / 1000) * (1001 / 1000 * h / 11) :=
        mul_le_mul (mul_le_mul hphi hK hK0 (by norm_num)) hl hl0 (by norm_num)
    _ ≤ h := by nlinarith

/-- The ideal weight outside a box of half-width M with 361·w ≤ (M − 1)². -/
theorem box_rest {h w : ℝ} {M : ℕ} (hh : 0 < h) (hw0 : 0 < w) (hM1 : 1 ≤ M)
    (ht : Real.exp (-(361 / 2)) ≤ h ^ 2) (hlow : 361 * w ≤ ((M : ℝ) - 1) ^ 2) :
    1 - ∑ c ∈ boxI M, (volume (pre w (cell c))).toReal / Real.pi ≤ 2 * h ^ 2 := by
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hρ2 : Real.exp (-((M : ℝ) + 1 / 2) ^ 2 / (2 * w)) ≤ h ^ 2 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) ht
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hr := rest_small hw0 (boxI M) hh.le fun y hy => (out_box hw0 M hy).trans hρ2
  have hpi := Real.pi_gt_three
  have e : 1 - (∑ c ∈ boxI M, (volume (pre w (cell c))).toReal) / Real.pi
      = (Real.pi - ∑ c ∈ boxI M, (volume (pre w (cell c))).toReal) / Real.pi := by
    field_simp
  rw [← Finset.sum_div, e, div_le_iff₀ Real.pi_pos]
  nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.2 hpi.le)]

theorem pair_bound_gen {h w δ : ℝ} {N : ℕ} {out : ℤ × ℤ → ℤ × ℤ} (hh : 0 < h)
    (hh6 : h ≤ 1 / 1000000) (hN : (N : ℝ) * h = 1) (hlogN : Real.log (N : ℝ) ≤ 89)
    (hHN : Hn N ≤ 90) (ht : Real.exp (-(361 / 2)) ≤ h ^ 2) (hw : 4095 ≤ w)
    (hHM : ∀ M : ℕ, (M : ℝ) ^ 2 ≤ 400 * w → Hn M ≤ 38)
    (hδ0 : 0 < δ) (hδ : δ ≤ h)
    (hlo : ∀ c, ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellM δ c → out k = c)
    (hhi : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k)) :
    ∃ M : ℕ,
      (∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 → out k ∈ boxI M) ∧
      (∑ c ∈ boxI M, (ncnt h N out c : ℝ) / nDisc h N = 1) ∧
      (∀ c ∈ boxI M, 0 < (volume (pre w (cell c))).toReal / Real.pi) ∧
      ∑ c ∈ boxI M, (volume (pre w (cell c))).toReal / Real.pi ≤ 1 ∧
      ∑ c ∈ boxI M, ((ncnt h N out c : ℝ) / nDisc h N) ^ 2
          / ((volume (pre w (cell c))).toReal / Real.pi)
        ≤ 1 + 2 ^ 35 * (w * h ^ 2) ∧
      1 - ∑ c ∈ boxI M, (volume (pre w (cell c))).toReal / Real.pi ≤ 2 * h ^ 2 := by
  classical
  have hw0 : 0 < w := by linarith
  have hNpos : (0 : ℝ) < N := by
    by_contra hn
    have : (N : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg N)
    rw [this, zero_mul] at hN
    exact zero_ne_one hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hδ6 : δ ≤ 1 / 1000000 := hδ.trans hh6
  have hδ3 : δ ≤ 1 / 1000 := by linarith
  -- the box
  set s := Real.sqrt w with hs
  have hs2 : s ^ 2 = w := Real.sq_sqrt hw0.le
  have hs63 : 63 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  set M : ℕ := ⌈19 * s⌉₊ + 1 with hMd
  have hc1 : 19 * s ≤ (⌈19 * s⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈19 * s⌉₊ : ℝ) < 19 * s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hMr : (M : ℝ) = (⌈19 * s⌉₊ : ℝ) + 1 := by rw [hMd]; push_cast; ring
  have hM1 : 1 ≤ M := by omega
  have hlow : 361 * w ≤ ((M : ℝ) - 1) ^ 2 := by
    rw [← hs2]
    nlinarith
  have hMM : 4 * w * Real.log N ≤ ((M : ℝ) - 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlogN (by positivity : (0 : ℝ) ≤ 4 * w)
    linarith
  have hM2 : (M : ℝ) ^ 2 ≤ 400 * w := by
    rw [← hs2]
    have : (M : ℝ) ≤ 20 * s := by linarith
    nlinarith
  have hM100 : (100 : ℝ) ≤ M := by linarith
  refine ⟨M, ?_⟩
  -- ε
  obtain ⟨ε, hD, hε⟩ := eps_exists hh hh6 hN
  have hε1 : |ε| < 1 := by linarith
  have hnD : 0 < nDisc h N := by
    have h1 : 0 < 1 + ε := by have := neg_abs_le ε; linarith
    have hp : 0 < (nDisc h N : ℝ) * h ^ 2 := by rw [hD]; positivity
    have : (0 : ℝ) < nDisc h N := by
      by_contra hn
      have h0 : (nDisc h N : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg _)
      rw [h0, zero_mul] at hp
      exact lt_irrefl _ hp
    exact_mod_cast this
  obtain ⟨f1, f2, f3⟩ := pair_facts (out := out) hh hw0 hδ0 hδ3 hN hM1 hMM hhi hnD
  have hrest := box_rest hh hw0 hM1 ht hlow
  refine ⟨fun k hk h0 h1 => out_in_box hh hw0 hδ0 hδ3 hN hM1 hMM h0 h1 (hhi k hk h0 h1),
    f1, f2, f3, ?_, hrest⟩
  clear hrest
  -- the tail
  have hρ2 : Real.exp (-((M : ℝ) + 1 / 2) ^ 2 / (2 * w)) ≤ h ^ 2 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) ht
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hV : ∀ c ∈ (boxI M).filter (fun c : ℤ × ℤ => c ≠ 0),
      Real.exp ((bb2 δ c - aa2 δ c) / (2 * w)) ≤ 2 := fun c hc =>
    V_le_two hw hM2 hδ0.le hδ3 (Finset.mem_filter.mp hc).1
  have hnh : (1 - -1 : ℝ) / ((2 * N : ℕ) : ℝ) ≤ h := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have pj := pair_join (out := out) (V := 2) (η := 1 / 10) (ε := ε) (ρ := h) hh hw0 hδ0 hδ3
    hN hM1 hMM hV (by norm_num) (by linarith) (by norm_num) hlo hhi hε1 hD hh.le hρ2
    (n0 := 11 * N) (by omega) (zero_pieces hh hw hδ0 hδ6 hN) (n' := 2 * N) (by omega) hnh
  refine pj.trans ?_
  have hE1 : Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w)) ≤ 2 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) exp_069
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hE0 : Real.exp (-(1 / 2 - δ) ^ 2 / (2 * w)) ≤ 1 :=
    (Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))).trans_eq Real.exp_zero
  have ha0 : ((11 * N : ℕ) : ℝ) * h = 11 := by
    push_cast
    rw [mul_assoc, hN, mul_one]
  have ha' : ((2 * N : ℕ) : ℝ) * h = 2 := by
    push_cast
    rw [mul_assoc, hN, mul_one]
  have bn := big_num (a0 := ((11 * N : ℕ) : ℝ)) (a' := ((2 * N : ℕ) : ℝ))
    (E0 := Real.exp (-(1 / 2 - δ) ^ 2 / (2 * w))) (E1 := Real.exp ((1 / 2 : ℝ) ^ 2 / (2 * w)))
    (Mr := (M : ℝ)) (HM := Hn M) (HN := Hn N) hh hh6 hw hδ0 hδ hε ha0 ha'
    (Real.exp_pos _).le hE0 (Real.exp_pos _).le hE1 hM100 hM2 (Hn_nonneg M) (hHM M hM2)
    (Hn_nonneg N) hHN
  linarith

theorem h_small {N h : ℝ} (hh : 0 < h) (hN : N * h = 1) (hb : 1000000 ≤ N) :
    h ≤ 1 / 1000000 := by
  nlinarith

theorem log_127 : Real.log ((2 : ℝ) ^ 127) ≤ 89 := by
  rw [Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

theorem h_sq {N h : ℝ} (hN : N * h = 1) (hNr : N = 2 ^ 127) : h ^ 2 = (1 / 2 : ℝ) ^ 254 := by
  have : h = N⁻¹ := eq_inv_of_mul_eq_one_right hN
  rw [this, hNr, ← inv_pow, ← pow_mul, one_div]

theorem M_le {M : ℕ} {w : ℝ} (hw2 : w ≤ 2 ^ 96) (hM : (M : ℝ) ^ 2 ≤ 400 * w) : M ≤ 2 ^ 53 := by
  have h2 : (400 : ℝ) * 2 ^ 96 ≤ ((2 : ℝ) ^ 53) ^ 2 := by norm_num
  have h3 : (M : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 53) ^ 2 :=
    hM.trans ((mul_le_mul_of_nonneg_left hw2 (by norm_num)).trans h2)
  have h4 : (M : ℝ) ≤ 2 ^ 53 := (abs_le_of_sq_le_sq' h3 (by positivity)).2
  exact_mod_cast h4

/-- The bound for one pair at h = 2^-127. -/
theorem pair_bound {h w δ : ℝ} {N : ℕ} {out : ℤ × ℤ → ℤ × ℤ} (hh : 0 < h)
    (hNe : N = 2 ^ 127) (hN : (N : ℝ) * h = 1) (hw : 4095 ≤ w) (hw2 : w ≤ 2 ^ 96)
    (hδ0 : 0 < δ) (hδ : δ ≤ h)
    (hlo : ∀ c, ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellM δ c → out k = c)
    (hhi : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k)) :
    ∃ M : ℕ,
      (∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 → out k ∈ boxI M) ∧
      (∑ c ∈ boxI M, (ncnt h N out c : ℝ) / nDisc h N = 1) ∧
      (∀ c ∈ boxI M, 0 < (volume (pre w (cell c))).toReal / Real.pi) ∧
      ∑ c ∈ boxI M, (volume (pre w (cell c))).toReal / Real.pi ≤ 1 ∧
      ∑ c ∈ boxI M, ((ncnt h N out c : ℝ) / nDisc h N) ^ 2
          / ((volume (pre w (cell c))).toReal / Real.pi)
        ≤ 1 + 2 ^ 35 * (w * h ^ 2) ∧
      1 - ∑ c ∈ boxI M, (volume (pre w (cell c))).toReal / Real.pi ≤ 2 * h ^ 2 := by
  have hNr : (N : ℝ) = 2 ^ 127 := by rw [hNe]; norm_num
  have hHN : Hn N ≤ 90 := by rw [hNe]; exact Hn_N
  have hb : (1000000 : ℝ) ≤ N := by rw [hNr]; norm_num
  have hlog : Real.log (N : ℝ) ≤ 89 := by rw [hNr]; exact log_127
  have ht : Real.exp (-(361 / 2)) ≤ h ^ 2 := tail_small.trans_eq (h_sq hN hNr).symm
  exact pair_bound_gen hh (h_small hh hN hb) hN hlog hHN ht hw
    (fun M hM => Hn_M (M_le hw2 hM)) hδ0 hδ hlo hhi

theorem two_178 {w : ℝ} (hw41 : w ≤ 2 ^ 41) :
    2 ^ 35 * (w * (1 / 2 : ℝ) ^ 254) ≤ (1 / 2 : ℝ) ^ 178 := by
  have e : (2 : ℝ) ^ 35 * (2 ^ 41 * (1 / 2 : ℝ) ^ 254) = (1 / 2 : ℝ) ^ 178 := by norm_num
  rw [← e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw41 (by positivity))
    (by positivity)

/-- The signer's distance from the grid, with no hypothesis on Σ P²/Q. -/
theorem signer_grid {ι : Type} [Fintype ι] [DecidableEq ι] {h w δ : ℝ} {N : ℕ}
    {out : ℤ × ℤ → ℤ × ℤ} (hh : 0 < h) (hNe : N = 2 ^ 127) (hN : (N : ℝ) * h = 1)
    (hw : 4095 ≤ w) (hw41 : w ≤ 2 ^ 41) (hδ0 : 0 < δ) (hδ : δ ≤ h)
    (hlo : ∀ c, ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellM δ c → out k = c)
    (hhi : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k))
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20) :
    ∃ M : ℕ, ∀ E : Finset (ι → ℤ × ℤ), E ⊆ Fintype.piFinset (fun _ : ι => boxI M) →
      ∑ f ∈ E, ∏ i, (ncnt h N out (f i) : ℝ) / nDisc h N
        ≤ ∑ f ∈ E, ∏ i, (volume (pre w (cell (f i)))).toReal / Real.pi
          + (1 / 2 : ℝ) ^ 74 := by
  have hw96 : w ≤ 2 ^ 96 := hw41.trans (by norm_num)
  have hNr : (N : ℝ) = 2 ^ 127 := by rw [hNe]; norm_num
  obtain ⟨M, -, f1, f2, f3, f4, -⟩ := pair_bound hh hNe hN hw hw96 hδ0 hδ hlo hhi
  have hx : ∑ c ∈ boxI M, ((ncnt h N out c : ℝ) / nDisc h N) ^ 2
      / ((volume (pre w (cell c))).toReal / Real.pi) ≤ 1 + (1 / 2 : ℝ) ^ 178 := by
    refine f4.trans (add_le_add le_rfl ?_)
    rw [h_sq hN hNr]
    exact two_178 hw41
  exact ⟨M, fun E hE => signer_distance (boxI M) _ _
    (fun c _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) f2 f1 f3 hx hk E hE⟩

end

#print axioms pair_bound
#print axioms signer_grid
