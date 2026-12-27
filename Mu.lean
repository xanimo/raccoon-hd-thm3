/-
The chance of one rounded commitment, μ of `hd_all`.

`mu_split`: draws of weight Q in two blocks a and b, with each draw of b held to a set that
depends on a, of weight at most ρ. the weight of all such (a, b) is at most ρ to the size of b.
-/
import Mathlib

open Finset

theorem mu_split {κ J α : Type} [Fintype κ] [Fintype J] [DecidableEq κ] [DecidableEq J]
    [DecidableEq α] (T : Finset α) (Q : α → ℝ) (hQ0 : ∀ c ∈ T, 0 ≤ Q c)
    (hQ1 : ∑ c ∈ T, Q c ≤ 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (F : (κ → α) → J → Finset α)
    (hρ : ∀ a j, ∑ c ∈ T.filter (fun c => c ∈ F a j), Q c ≤ ρ) :
    ∑ a ∈ Fintype.piFinset fun _ : κ => T,
      ∑ b ∈ (Fintype.piFinset fun _ : J => T).filter (fun b => ∀ j, b j ∈ F a j),
        (∏ i, Q (a i)) * ∏ j, Q (b j) ≤ ρ ^ Fintype.card J := by
  have hin : ∀ a, ∑ b ∈ (Fintype.piFinset fun _ : J => T).filter (fun b => ∀ j, b j ∈ F a j),
      ∏ j, Q (b j) ≤ ρ ^ Fintype.card J := by
    intro a
    have e : (Fintype.piFinset fun _ : J => T).filter (fun b => ∀ j, b j ∈ F a j)
        = Fintype.piFinset fun j : J => T.filter (fun c => c ∈ F a j) := by
      ext b
      simp only [mem_filter, Fintype.mem_piFinset]
      exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
    rw [e, ← Finset.prod_univ_sum]
    calc ∏ j : J, ∑ c ∈ T.filter (fun c => c ∈ F a j), Q c ≤ ∏ _j : J, ρ := by
          gcongr with j _
          · intro j _
            exact Finset.sum_nonneg fun c hc => hQ0 c (Finset.filter_subset _ _ hc)
          · exact hρ a j
      _ = ρ ^ Fintype.card J := by simp
  have hprod : ∀ a ∈ Fintype.piFinset fun _ : κ => T, 0 ≤ ∏ i, Q (a i) := fun a ha =>
    Finset.prod_nonneg fun i _ => hQ0 _ (Fintype.mem_piFinset.mp ha i)
  calc ∑ a ∈ Fintype.piFinset fun _ : κ => T,
        ∑ b ∈ (Fintype.piFinset fun _ : J => T).filter (fun b => ∀ j, b j ∈ F a j),
          (∏ i, Q (a i)) * ∏ j, Q (b j)
      ≤ ∑ a ∈ Fintype.piFinset fun _ : κ => T, (∏ i, Q (a i)) * ρ ^ Fintype.card J := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hin a) (hprod a ha)
    _ = (∑ c ∈ T, Q c) ^ Fintype.card κ * ρ ^ Fintype.card J := by
        rw [← Finset.sum_mul, ← Finset.prod_univ_sum]
        simp
    _ ≤ 1 * ρ ^ Fintype.card J :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (Finset.sum_nonneg hQ0) hQ1)
          (pow_nonneg hρ0 _)
    _ = ρ ^ Fintype.card J := one_mul _

#print axioms mu_split
