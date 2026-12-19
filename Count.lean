/-
Counting bounds for the events `until_bad` leaves, for uniform tweaks.

`collide_pair`: tuples with two given coordinates equal are at most a 1/|α| fraction.
`birthday`: tuples that are not injective are at most a C(n,2)/|α| fraction.
`guess`: tuples with a given coordinate in a set S fixed beforehand are at most an |S|/|α| fraction.
-/
import Mathlib

open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Among n-tuples, those with coordinates i ≠ j equal number at most |α|^n / |α|. -/
theorem collide_pair (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (univ.filter fun f : Fin n → α => f i = f j).card * Fintype.card α
      ≤ Fintype.card α ^ n := by
  have h : ((univ.filter fun f : Fin n → α => f i = f j) ×ˢ (univ : Finset α)).card
      ≤ (univ : Finset (Fin n → α)).card := by
    refine card_le_card_of_injOn (fun p => Function.update p.1 j p.2) (fun _ _ => mem_univ _) ?_
    rintro ⟨f, a⟩ hp ⟨g, b⟩ hq h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at hp hq
    simp only at h
    have hab : a = b := by simpa using congrFun h j
    have hk : ∀ k, k ≠ j → f k = g k := by
      intro k hk
      simpa [Function.update_of_ne hk] using congrFun h k
    have hfg : f = g := by
      funext k
      by_cases hkj : k = j
      · rw [hkj, ← hp, ← hq]; exact hk i hij
      · exact hk k hkj
    rw [hfg, hab]
  simpa [card_product, Fintype.card_pi, Fintype.card_fin] using h

/-- The birthday bound: n-tuples that are not injective number at most C(n,2) · |α|^n / |α|. -/
theorem birthday (n : ℕ) :
    (univ.filter fun f : Fin n → α => ¬ Function.Injective f).card * Fintype.card α
      ≤ n.choose 2 * Fintype.card α ^ n := by
  let P : Finset (Fin n) → Finset (Fin n → α) := fun t =>
    univ.filter fun f => ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ f i = f j
  have hsub : (univ.filter fun f : Fin n → α => ¬ Function.Injective f)
      ⊆ (powersetCard 2 (univ : Finset (Fin n))).biUnion P := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hf
    obtain ⟨i, j, hfij, hne⟩ := hf
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and, P, mem_filter, mem_univ]
    exact ⟨{i, j}, card_pair hne, i, by simp, j, by simp, hne, hfij⟩
  have hP : ∀ t ∈ powersetCard 2 (univ : Finset (Fin n)),
      (P t).card * Fintype.card α ≤ Fintype.card α ^ n := by
    intro t ht
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (collide_pair n a b hab)
    intro f hf
    simp only [P, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    obtain ⟨i, hi, j, hj, hne, h⟩ := hf
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hne
    · exact h
    · exact h.symm
    · exact absurd rfl hne
  calc (univ.filter fun f : Fin n → α => ¬ Function.Injective f).card * Fintype.card α
      ≤ ((powersetCard 2 (univ : Finset (Fin n))).biUnion P).card * Fintype.card α :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ t ∈ powersetCard 2 (univ : Finset (Fin n)), (P t).card) * Fintype.card α :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ t ∈ powersetCard 2 (univ : Finset (Fin n)), (P t).card * Fintype.card α := by
        rw [sum_mul]
    _ ≤ ∑ _t ∈ powersetCard 2 (univ : Finset (Fin n)), Fintype.card α ^ n := sum_le_sum hP
    _ = n.choose 2 * Fintype.card α ^ n := by
        simp [card_powersetCard]

/-- Guessing: n-tuples whose coordinate i lands in a set S fixed beforehand number at most
|S| · |α|^n / |α|. -/
theorem guess (n : ℕ) (i : Fin n) (S : Finset α) :
    (univ.filter fun f : Fin n → α => f i ∈ S).card * Fintype.card α
      ≤ S.card * Fintype.card α ^ n := by
  have h : ((univ.filter fun f : Fin n → α => f i ∈ S) ×ˢ (univ : Finset α)).card
      ≤ (S ×ˢ (univ : Finset (Fin n → α))).card := by
    refine card_le_card_of_injOn (fun p => (p.1 i, Function.update p.1 i p.2)) ?_ ?_
    · rintro ⟨f, a⟩ hp
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at hp ⊢
      exact hp
    · rintro ⟨f, a⟩ _ ⟨g, b⟩ _ h
      simp only [Prod.mk.injEq] at h
      have hab : a = b := by simpa using congrFun h.2 i
      have hfg : f = g := by
        funext k
        by_cases hk : k = i
        · rw [hk]; exact h.1
        · simpa [Function.update_of_ne hk] using congrFun h.2 k
      rw [hfg, hab]
  simpa [card_product, Fintype.card_pi, Fintype.card_fin] using h

#print axioms birthday
#print axioms guess
