/-
`chi_event` with the added term scaled by the ideal chance of the event.

`chi_sharp`: P(E) ≤ Q(E) + √((Σ P²/Q − 1)·Q(E)), by Cauchy and Schwarz on (P − Q)/√Q and √Q
over E. `signer_sharp`: with the numbers of `signer_distance` the added term is
2^-73·√Q(E), so an event of ideal chance x has chance at most x + 2^-73·√x and the 2^-74 of
`signer_distance` is not a floor.
-/
import Chi

open Finset

noncomputable section

section event
variable {α : Type}

theorem chi_sharp (T E : Finset α) (P Q : α → ℝ)
    (hQ : ∀ c ∈ T, 0 < Q c) (hP1 : ∑ c ∈ T, P c = 1) (hQ1 : ∑ c ∈ T, Q c ≤ 1) (hE : E ⊆ T) :
    ∑ c ∈ E, P c
      ≤ ∑ c ∈ E, Q c + Real.sqrt ((∑ c ∈ T, P c ^ 2 / Q c - 1) * ∑ c ∈ E, Q c) := by
  have hQE : ∀ c ∈ E, 0 < Q c := fun c hc => hQ c (hE hc)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun c => (P c - Q c) / Real.sqrt (Q c))
    (fun c => Real.sqrt (Q c))
  have e1 : ∑ c ∈ E, (P c - Q c) / Real.sqrt (Q c) * Real.sqrt (Q c) = ∑ c ∈ E, (P c - Q c) :=
    Finset.sum_congr rfl fun c hc => div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hQE c hc)).ne'
  have e2 : ∑ c ∈ E, ((P c - Q c) / Real.sqrt (Q c)) ^ 2 = ∑ c ∈ E, (P c - Q c) ^ 2 / Q c :=
    Finset.sum_congr rfl fun c hc => by rw [div_pow, Real.sq_sqrt (hQE c hc).le]
  have e3 : ∑ c ∈ E, Real.sqrt (Q c) ^ 2 = ∑ c ∈ E, Q c :=
    Finset.sum_congr rfl fun c hc => Real.sq_sqrt (hQE c hc).le
  rw [e1, e2, e3] at hcs
  have hX : ∑ c ∈ E, (P c - Q c) ^ 2 / Q c ≤ ∑ c ∈ T, P c ^ 2 / Q c - 1 := by
    have h1 : ∑ c ∈ E, (P c - Q c) ^ 2 / Q c ≤ ∑ c ∈ T, (P c - Q c) ^ 2 / Q c :=
      Finset.sum_le_sum_of_subset_of_nonneg hE fun c hc _ =>
        div_nonneg (sq_nonneg _) (hQ c hc).le
    have h2 : ∑ c ∈ T, (P c - Q c) ^ 2 / Q c
        = ∑ c ∈ T, P c ^ 2 / Q c - 2 * ∑ c ∈ T, P c + ∑ c ∈ T, Q c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have := (hQ c hc).ne'
      field_simp
      ring
    rw [h2, hP1] at h1
    linarith
  have hQs : 0 ≤ ∑ c ∈ E, Q c := Finset.sum_nonneg fun c hc => (hQE c hc).le
  have hle : (∑ c ∈ E, (P c - Q c)) ^ 2 ≤ (∑ c ∈ T, P c ^ 2 / Q c - 1) * ∑ c ∈ E, Q c :=
    le_trans hcs (mul_le_mul_of_nonneg_right hX hQs)
  have hs : ∑ c ∈ E, (P c - Q c)
      ≤ Real.sqrt ((∑ c ∈ T, P c ^ 2 / Q c - 1) * ∑ c ∈ E, Q c) :=
    Real.le_sqrt_of_sq_le hle
  rw [Finset.sum_sub_distrib] at hs
  linarith

end event

section power
variable {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- `signer_distance` with the added term scaled by the root of the ideal chance. -/
theorem signer_sharp (T : Finset α) (P Q : α → ℝ)
    (hQ : ∀ c ∈ T, 0 < Q c) (hP1 : ∑ c ∈ T, P c = 1) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, P c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20)
    (E : Finset (ι → α)) (hE : E ⊆ Fintype.piFinset fun _ : ι => T) :
    ∑ f ∈ E, ∏ i, P (f i)
      ≤ ∑ f ∈ E, ∏ i, Q (f i) + (1 / 2 : ℝ) ^ 73 * Real.sqrt (∑ f ∈ E, ∏ i, Q (f i)) := by
  have hQp : ∀ f ∈ Fintype.piFinset fun _ : ι => T, 0 < ∏ i, Q (f i) := fun f hf =>
    Finset.prod_pos fun i _ => hQ _ (Fintype.mem_piFinset.mp hf i)
  have h := chi_sharp (Fintype.piFinset fun _ : ι => T) E (fun f => ∏ i, P (f i))
    (fun f => ∏ i, Q (f i)) hQp (by rw [sum_pi_prod, hP1, one_pow])
    (by rw [sum_pi_prod]
        exact pow_le_one₀ (Finset.sum_nonneg fun c hc => (hQ c hc).le) hQ1) hE
  rw [r2_pow (ι := ι) T P Q] at h
  have hk' : (Fintype.card ι : ℝ) ≤ 1152 * 2 ^ 20 := by exact_mod_cast hk
  have hb : 2 * (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ^ 178 ≤ ((1 / 2 : ℝ) ^ 73) ^ 2 := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ 178 := by positivity
    calc 2 * (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ^ 178
        ≤ 2 * (1152 * 2 ^ 20) * (1 / 2 : ℝ) ^ 178 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by norm_num)) this.le
      _ ≤ ((1 / 2 : ℝ) ^ 73) ^ 2 := by norm_num
  have hS0 : 0 ≤ ∑ c ∈ T, P c ^ 2 / Q c :=
    Finset.sum_nonneg fun c hc => div_nonneg (sq_nonneg _) (hQ c hc).le
  have h1 : (∑ c ∈ T, P c ^ 2 / Q c) ^ Fintype.card ι - 1 ≤ ((1 / 2 : ℝ) ^ 73) ^ 2 :=
    le_trans (le_trans (sub_le_sub_right (pow_le_pow_left₀ hS0 hx _) _)
      (pow_sub_one_le _ (by positivity) _ (le_trans hb (by norm_num)))) hb
  have hQs : 0 ≤ ∑ f ∈ E, ∏ i, Q (f i) := Finset.sum_nonneg fun f hf => (hQp f (hE hf)).le
  have h2 : Real.sqrt (((∑ c ∈ T, P c ^ 2 / Q c) ^ Fintype.card ι - 1) * ∑ f ∈ E, ∏ i, Q (f i))
      ≤ (1 / 2 : ℝ) ^ 73 * Real.sqrt (∑ f ∈ E, ∏ i, Q (f i)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 73), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h1 hQs)
  linarith

end power

end

#print axioms chi_sharp
#print axioms signer_sharp
