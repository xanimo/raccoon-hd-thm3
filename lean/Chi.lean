/-
From the divergence of one sample to the probability of an event over many.

P is the law of what a sampler returns and Q the ideal law, on a finite set T of values that
holds everything the sampler can return, so P sums to 1 on T and Q to at most 1. With
S = Σ_T P²/Q, which is 1 plus the χ² divergence of P from Q counted over all values,
`chi_event` says P(E) ≤ Q(E) + √(S − 1)/2 for every event E. `r2_pow` says S of k independent
samples is S^k, `chi_event_pow` is `chi_event` for them, and `pow_sub_one_le` bounds S^k − 1 by
2·k·(S − 1). `sampler_event` joins them and `signer_distance` is the numbers of the signer.
`push_event` writes the probability that a function of a uniform sample lands in E as a sum
of its law, and `cell_alg` is the step from counts and areas to one term of the χ²
sum in `sampler-distance.md`.
-/
import Mathlib

open Finset

section event
variable {α : Type} [DecidableEq α]

/-- P(E) ≤ Q(E) + √(Σ P²/Q − 1)/2. -/
theorem chi_event (T E : Finset α) (P Q : α → ℝ) (hP : ∀ c ∈ T, 0 ≤ P c)
    (hQ : ∀ c ∈ T, 0 < Q c) (hP1 : ∑ c ∈ T, P c = 1) (hQ1 : ∑ c ∈ T, Q c ≤ 1) (hE : E ⊆ T) :
    ∑ c ∈ E, P c ≤ ∑ c ∈ E, Q c + 1 / 2 * Real.sqrt (∑ c ∈ T, P c ^ 2 / Q c - 1) := by
  set r := 1 - ∑ c ∈ T, Q c with hr
  set u := ∑ c ∈ T, |P c - Q c| with hu
  set X := ∑ c ∈ T, (P c - Q c) ^ 2 / Q c with hX
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun c hc => div_nonneg (sq_nonneg _) (hQ c hc).le
  have hm0 : 0 ≤ ∑ c ∈ T, Q c := Finset.sum_nonneg fun c hc => (hQ c hc).le
  -- the part of P − Q above 0
  have h1 : ∑ c ∈ E, (P c - Q c) ≤ (u + r) / 2 := by
    have ha : ∑ c ∈ E, (P c - Q c) ≤ ∑ c ∈ T, (|P c - Q c| + (P c - Q c)) / 2 := by
      refine le_trans (Finset.sum_le_sum fun c _ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hE fun c _ _ => ?_)
      · have := le_abs_self (P c - Q c)
        linarith
      · have := neg_abs_le (P c - Q c)
        linarith
    have hb : ∑ c ∈ T, (|P c - Q c| + (P c - Q c)) / 2 = (u + r) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP1]
    linarith
  -- cauchy-schwarz
  have hQpos : 0 < ∑ c ∈ T, Q c := by
    have hne : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hP1
      exact zero_ne_one hP1
    exact Finset.sum_pos hQ hne
  have h2 : u ^ 2 ≤ X * ∑ c ∈ T, Q c := by
    have := Finset.sq_sum_div_le_sum_sq_div T (fun c => |P c - Q c|) hQ
    simp only [sq_abs] at this
    exact (div_le_iff₀ hQpos).mp this
  have h3 : X = ∑ c ∈ T, P c ^ 2 / Q c - 1 - r := by
    have e : ∀ c ∈ T, (P c - Q c) ^ 2 / Q c = P c ^ 2 / Q c - 2 * P c + Q c := by
      intro c hc
      have := (hQ c hc).ne'
      field_simp
      ring
    rw [hX, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hP1, hr]
    ring
  have hm : ∑ c ∈ T, Q c = 1 - r := by rw [hr]; ring
  rw [hm] at h2
  have h4 : 2 * u ≤ X + (1 - r) := by
    have hm1 : 0 ≤ 1 - r := by rw [← hm]; exact hm0
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    nlinarith [sq_nonneg (X - (1 - r))]
  have h5 : (u + r) ^ 2 ≤ X + r := by nlinarith [mul_nonneg hr0 hu0]
  have h6 : u + r ≤ Real.sqrt (X + r) := by
    have := Real.sqrt_le_sqrt h5
    rwa [Real.sqrt_sq (by positivity)] at this
  have h7 : X + r = ∑ c ∈ T, P c ^ 2 / Q c - 1 := by rw [h3]; ring
  rw [h7] at h6
  have h8 : ∑ c ∈ E, P c = ∑ c ∈ E, Q c + ∑ c ∈ E, (P c - Q c) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [h8]
  linarith

end event

section power
variable {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Σ P²/Q of k independent samples is the k-th power. -/
theorem r2_pow (T : Finset α) (P Q : α → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun _ : ι => T), (∏ i, P (f i)) ^ 2 / (∏ i, Q (f i))
      = (∑ c ∈ T, P c ^ 2 / Q c) ^ Fintype.card ι := by
  have e : ∀ f : ι → α, (∏ i, P (f i)) ^ 2 / ∏ i, Q (f i) = ∏ i, (P (f i) ^ 2 / Q (f i)) := by
    intro f
    rw [← Finset.prod_pow, Finset.prod_div_distrib]
  simp only [e]
  refine (Finset.prod_univ_sum (t := fun _ : ι => T) (f := fun _ c => P c ^ 2 / Q c)).symm.trans ?_
  simp [Finset.prod_const, Finset.card_univ]

theorem sum_pi_prod (T : Finset α) (P : α → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun _ : ι => T), ∏ i, P (f i)
      = (∑ c ∈ T, P c) ^ Fintype.card ι := by
  refine (Finset.prod_univ_sum (t := fun _ : ι => T) (f := fun _ c => P c)).symm.trans ?_
  simp [Finset.prod_const, Finset.card_univ]

/-- `chi_event` for k independent samples. -/
theorem chi_event_pow (T : Finset α) (P Q : α → ℝ) (hP : ∀ c ∈ T, 0 ≤ P c)
    (hQ : ∀ c ∈ T, 0 < Q c) (hP1 : ∑ c ∈ T, P c = 1) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (E : Finset (ι → α)) (hE : E ⊆ Fintype.piFinset fun _ : ι => T) :
    ∑ f ∈ E, ∏ i, P (f i) ≤ ∑ f ∈ E, ∏ i, Q (f i)
      + 1 / 2 * Real.sqrt ((∑ c ∈ T, P c ^ 2 / Q c) ^ Fintype.card ι - 1) := by
  rw [← r2_pow (ι := ι) T P Q]
  refine chi_event (Fintype.piFinset fun _ : ι => T) E (fun f => ∏ i, P (f i))
    (fun f => ∏ i, Q (f i)) ?_ ?_ ?_ ?_ hE
  · intro f hf
    exact Finset.prod_nonneg fun i _ => hP _ (Fintype.mem_piFinset.mp hf i)
  · intro f hf
    exact Finset.prod_pos fun i _ => hQ _ (Fintype.mem_piFinset.mp hf i)
  · rw [sum_pi_prod, hP1, one_pow]
  · rw [sum_pi_prod]
    exact pow_le_one₀ (Finset.sum_nonneg fun c hc => (hQ c hc).le) hQ1

end power

/-- (1 + x)^k − 1 ≤ 2·k·x when 2·k·x ≤ 1. -/
theorem pow_sub_one_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 2 * k * x ≤ 1) :
    (1 + x) ^ k - 1 ≤ 2 * k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : 2 * (k : ℝ) * x ≤ 1 := by
      push_cast at hk
      nlinarith
    have h := ih hk'
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg h0 hx, mul_nonneg (mul_nonneg h0 hx) hx]

section push
variable {Ω β : Type} [Fintype Ω] [DecidableEq β]

/-- The chance that f of a uniform ω lands in E, as a sum of the law of f. -/
theorem push_event (f : Ω → β) (E : Finset β) :
    ((univ.filter fun ω => f ω ∈ E).card : ℝ) / Fintype.card Ω
      = ∑ c ∈ E, ((univ.filter fun ω => f ω = c).card : ℝ) / Fintype.card Ω := by
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  refine (Finset.card_eq_sum_card_fiberwise (f := f) (s := univ.filter fun ω => f ω ∈ E)
    (t := E) (fun ω hω => (Finset.mem_filter.mp (Finset.mem_coe.mp hω)).2)).trans ?_
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩

end push

/-- One term of the χ² sum from a count and an area. n of the nD grid points go to a cell of
area A, the ideal chance of the cell is A/π, and the nD points of spacing h cover π·(1 + ε). -/
theorem cell_alg (n nD h A ε : ℝ) (hA : 0 < A) (hε : |ε| < 1)
    (hD : nD * h ^ 2 = Real.pi * (1 + ε)) :
    (n / nD - A / Real.pi) ^ 2 / (A / Real.pi)
      ≤ 2 / (Real.pi * (1 - |ε|) ^ 2) * ((n * h ^ 2 - A) ^ 2 / A + ε ^ 2 * A) := by
  have hpi := Real.pi_pos
  have h1 : 0 < 1 + ε := by have := neg_abs_le ε; linarith
  have h2 : 0 < 1 - |ε| := by linarith
  have hnD : nD ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hD
    have := mul_pos hpi h1
    linarith
  have hh : h ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hD
    have := mul_pos hpi h1
    linarith
  have hh' : h ≠ 0 := fun h0 => hh (by rw [h0]; ring)
  have e : n / nD = n * h ^ 2 / (Real.pi * (1 + ε)) := by
    rw [← hD]
    field_simp
  rw [e]
  have e2 : (n * h ^ 2 / (Real.pi * (1 + ε)) - A / Real.pi) ^ 2 / (A / Real.pi)
      = (n * h ^ 2 - A - ε * A) ^ 2 / (Real.pi * (1 + ε) ^ 2 * A) := by
    field_simp
    ring
  rw [e2]
  have h3 : (n * h ^ 2 - A - ε * A) ^ 2 ≤ 2 * ((n * h ^ 2 - A) ^ 2 + ε ^ 2 * A ^ 2) := by
    nlinarith [sq_nonneg (n * h ^ 2 - A + ε * A)]
  have h4 : (1 - |ε|) ^ 2 ≤ (1 + ε) ^ 2 := by
    have := neg_abs_le ε
    nlinarith
  have e3 : 2 / (Real.pi * (1 - |ε|) ^ 2) * ((n * h ^ 2 - A) ^ 2 / A + ε ^ 2 * A)
      = 2 * ((n * h ^ 2 - A) ^ 2 + ε ^ 2 * A ^ 2) / (Real.pi * (1 - |ε|) ^ 2 * A) := by
    field_simp
  rw [e3]
  refine le_trans (div_le_div_of_nonneg_right h3 (by positivity)) ?_
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  gcongr

section signer
variable {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- k independent samples whose Σ P²/Q is at most 1 + x each, with 2·k·x ≤ 1: every event has
chance at most its ideal chance plus √(2·k·x)/2. -/
theorem sampler_event (T : Finset α) (P Q : α → ℝ) (hP : ∀ c ∈ T, 0 ≤ P c)
    (hQ : ∀ c ∈ T, 0 < Q c) (hP1 : ∑ c ∈ T, P c = 1) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (x : ℝ) (hx0 : 0 ≤ x) (hx : ∑ c ∈ T, P c ^ 2 / Q c ≤ 1 + x)
    (hk : 2 * (Fintype.card ι : ℝ) * x ≤ 1)
    (E : Finset (ι → α)) (hE : E ⊆ Fintype.piFinset fun _ : ι => T) :
    ∑ f ∈ E, ∏ i, P (f i) ≤ ∑ f ∈ E, ∏ i, Q (f i)
      + 1 / 2 * Real.sqrt (2 * (Fintype.card ι : ℝ) * x) := by
  have h := chi_event_pow (ι := ι) T P Q hP hQ hP1 hQ1 E hE
  have hS0 : 0 ≤ ∑ c ∈ T, P c ^ 2 / Q c :=
    Finset.sum_nonneg fun c hc => div_nonneg (sq_nonneg _) (hQ c hc).le
  have h1 : (∑ c ∈ T, P c ^ 2 / Q c) ^ Fintype.card ι - 1 ≤ 2 * (Fintype.card ι : ℝ) * x :=
    le_trans (sub_le_sub_right (pow_le_pow_left₀ hS0 hx _) _)
      (pow_sub_one_le x hx0 _ hk)
  have h2 := Real.sqrt_le_sqrt h1
  linarith

/-- The numbers of `sampler-distance.md`: at most 1152·2^20 pairs, each within 2^-178, give
2^-74 on every event. -/
theorem signer_distance (T : Finset α) (P Q : α → ℝ) (hP : ∀ c ∈ T, 0 ≤ P c)
    (hQ : ∀ c ∈ T, 0 < Q c) (hP1 : ∑ c ∈ T, P c = 1) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, P c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20)
    (E : Finset (ι → α)) (hE : E ⊆ Fintype.piFinset fun _ : ι => T) :
    ∑ f ∈ E, ∏ i, P (f i) ≤ ∑ f ∈ E, ∏ i, Q (f i) + (1 / 2 : ℝ) ^ 74 := by
  have hk' : (Fintype.card ι : ℝ) ≤ 1152 * 2 ^ 20 := by exact_mod_cast hk
  have hb : 2 * (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ^ 178 ≤ ((1 / 2 : ℝ) ^ 73) ^ 2 := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ 178 := by positivity
    calc 2 * (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ^ 178
        ≤ 2 * (1152 * 2 ^ 20) * (1 / 2 : ℝ) ^ 178 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by norm_num)) this.le
      _ ≤ ((1 / 2 : ℝ) ^ 73) ^ 2 := by norm_num
  have h := sampler_event (ι := ι) T P Q hP hQ hP1 hQ1 ((1 / 2 : ℝ) ^ 178) (by positivity) hx
    (le_trans hb (by norm_num)) E hE
  have h2 : Real.sqrt (2 * (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ^ 178) ≤ (1 / 2 : ℝ) ^ 73 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hb⟩
  have h3 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 73 = (1 / 2 : ℝ) ^ 74 := by ring
  linarith

end signer

#print axioms chi_event
#print axioms sampler_event
#print axioms signer_distance
#print axioms chi_event_pow
#print axioms pow_sub_one_le
#print axioms push_event
#print axioms cell_alg
