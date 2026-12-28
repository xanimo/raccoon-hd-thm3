/-
Counting bounds for the events `until_bad` leaves, for uniform tweaks.

`collide_pair`: tuples with two given coordinates equal are at most a 1/|α| fraction.
`birthday`: tuples that are not injective are at most a C(n,2)/|α| fraction.
`guess`: tuples with a given coordinate in a set S fixed beforehand are at most an |S|/|α| fraction.
`adaptive_guess`: a guesser that sees each value before naming more, and names q elements in
all, hits a value still to come on at most a q·m/|α| fraction of m-tuples.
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

/-- An adaptive guesser of values it has not been shown: it stops, names a set, or asks for
the next value and goes on with it. -/
inductive Guesser (α : Type) : Type
  | done : Guesser α
  | guess : Finset α → Guesser α → Guesser α
  | next : (α → Guesser α) → Guesser α

/-- With m values still to come, some named set contains a value that came later. -/
def Guesser.hit : Guesser α → (m : ℕ) → (Fin m → α) → Prop
  | .done, _, _ => False
  | .guess S k, m, ρ => (∃ i, ρ i ∈ S) ∨ k.hit m ρ
  | .next _, 0, _ => False
  | .next k, m + 1, ρ => (k (ρ 0)).hit m (Fin.tail ρ)

/-- The most elements named along any path. -/
def Guesser.cost : Guesser α → ℕ
  | .done => 0
  | .guess S k => S.card + k.cost
  | .next k => univ.sup fun a => (k a).cost

open Classical in
/-- Adaptive guessing: a guesser that names at most q elements hits one of m uniform values
still to come on at most a q·m/|α| fraction of them. -/
theorem adaptive_guess (t : Guesser α) (m : ℕ) :
    (univ.filter fun ρ : Fin m → α => t.hit m ρ).card * Fintype.card α
      ≤ t.cost * m * Fintype.card α ^ m := by
  induction t generalizing m with
  | done =>
    have : (univ.filter fun ρ : Fin m → α => Guesser.done.hit m ρ) = ∅ :=
      filter_eq_empty_iff.mpr fun _ _ h => by simp [Guesser.hit] at h
    rw [this]; simp
  | guess S k ih =>
    have hsub : (univ.filter fun ρ : Fin m → α => (Guesser.guess S k).hit m ρ)
        ⊆ ((univ : Finset (Fin m)).biUnion fun i => univ.filter fun ρ : Fin m → α => ρ i ∈ S)
          ∪ univ.filter fun ρ : Fin m → α => k.hit m ρ := by
      intro ρ hρ
      have hρ' : (∃ i, ρ i ∈ S) ∨ k.hit m ρ := (mem_filter.mp hρ).2
      simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
      exact hρ'
    have h1 : ((univ : Finset (Fin m)).biUnion fun i =>
        univ.filter fun ρ : Fin m → α => ρ i ∈ S).card * Fintype.card α
        ≤ m * (S.card * Fintype.card α ^ m) := by
      calc _ ≤ (∑ i : Fin m, (univ.filter fun ρ : Fin m → α => ρ i ∈ S).card) * Fintype.card α :=
            Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ i : Fin m, (univ.filter fun ρ : Fin m → α => ρ i ∈ S).card * Fintype.card α := by
            rw [sum_mul]
        _ ≤ ∑ _i : Fin m, S.card * Fintype.card α ^ m := sum_le_sum fun i _ => by
            convert guess m i S
        _ = m * (S.card * Fintype.card α ^ m) := by simp
    calc _ ≤ (((univ : Finset (Fin m)).biUnion fun i =>
            univ.filter fun ρ : Fin m → α => ρ i ∈ S)
          ∪ univ.filter fun ρ : Fin m → α => k.hit m ρ).card * Fintype.card α :=
          Nat.mul_le_mul_right _ (card_le_card hsub)
      _ ≤ m * (S.card * Fintype.card α ^ m) + k.cost * m * Fintype.card α ^ m := by
          refine le_trans (Nat.mul_le_mul_right _ (card_union_le _ _)) ?_
          rw [add_mul]
          exact Nat.add_le_add h1 (ih m)
      _ = (Guesser.guess S k).cost * m * Fintype.card α ^ m := by
          simp only [Guesser.cost]; ring
  | next k ih =>
    cases m with
    | zero =>
      have : (univ.filter fun ρ : Fin 0 → α => (Guesser.next k).hit 0 ρ) = ∅ :=
        filter_eq_empty_iff.mpr fun _ _ h => by simp [Guesser.hit] at h
      rw [this]; simp
    | succ m =>
      let s := univ.filter fun ρ : Fin (m + 1) → α => (Guesser.next k).hit (m + 1) ρ
      have hfib : ∀ a : α, (s.filter fun ρ => ρ 0 = a).card
          ≤ (univ.filter fun ρ : Fin m → α => (k a).hit m ρ).card := by
        intro a
        refine card_le_card_of_injOn Fin.tail ?_ ?_
        · intro ρ hρ
          have h0 : ρ 0 = a := (mem_filter.mp hρ).2
          have h1 : (k (ρ 0)).hit m (Fin.tail ρ) := (mem_filter.mp (mem_filter.mp hρ).1).2
          have : (k a).hit m (Fin.tail ρ) := h0 ▸ h1
          simpa using this
        · intro ρ hρ ρ' hρ' h
          have e : ρ 0 = ρ' 0 := (mem_filter.mp hρ).2.trans (mem_filter.mp hρ').2.symm
          rw [← Fin.cons_self_tail ρ, ← Fin.cons_self_tail ρ', h, e]
      have hc : ∀ a : α, (k a).cost ≤ (Guesser.next k).cost := fun a =>
        le_sup (f := fun a => (k a).cost) (mem_univ a)
      calc s.card * Fintype.card α
          = (∑ a : α, (s.filter fun ρ => ρ 0 = a).card) * Fintype.card α := by
            rw [← card_eq_sum_card_fiberwise (f := fun ρ : Fin (m + 1) → α => ρ 0)
              (fun _ _ => mem_univ _)]
        _ = ∑ a : α, (s.filter fun ρ => ρ 0 = a).card * Fintype.card α := by rw [sum_mul]
        _ ≤ ∑ _a : α, (Guesser.next k).cost * m * Fintype.card α ^ m :=
            sum_le_sum fun a _ => (Nat.mul_le_mul_right _ (hfib a)).trans
              ((ih a m).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hc a))))
        _ = (Guesser.next k).cost * m * Fintype.card α ^ (m + 1) := by
            simp only [sum_const, card_univ, smul_eq_mul]; ring
        _ ≤ (Guesser.next k).cost * (m + 1) * Fintype.card α ^ (m + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ m))

/-- An adaptive avoider: before each value it names a set, then it is shown the value. -/
inductive Avoid (α : Type) : Type
  | done : Avoid α
  | next : Finset α → (α → Avoid α) → Avoid α

/-- With m values to come, some value lands in the set named just before it. -/
def Avoid.hit : Avoid α → (m : ℕ) → (Fin m → α) → Prop
  | .done, _, _ => False
  | .next _ _, 0, _ => False
  | .next S k, m + 1, ρ => ρ 0 ∈ S ∨ (k (ρ 0)).hit m (Fin.tail ρ)

/-- Every set named has at most q elements. -/
def Avoid.le : Avoid α → ℕ → Prop
  | .done, _ => True
  | .next S k, q => S.card ≤ q ∧ ∀ a, (k a).le q

open Classical in
/-- An avoider that names at most q elements before each value is hit on at most a q·m/|α|
fraction of m uniform values. -/
theorem avoid_count (t : Avoid α) (q m : ℕ) (h : t.le q) :
    (univ.filter fun ρ : Fin m → α => t.hit m ρ).card * Fintype.card α
      ≤ q * m * Fintype.card α ^ m := by
  induction t generalizing m with
  | done =>
    have : (univ.filter fun ρ : Fin m → α => Avoid.done.hit m ρ) = ∅ :=
      filter_eq_empty_iff.mpr fun _ _ h => by simp [Avoid.hit] at h
    rw [this]; simp
  | next S k ih =>
    cases m with
    | zero =>
      have : (univ.filter fun ρ : Fin 0 → α => (Avoid.next S k).hit 0 ρ) = ∅ :=
        filter_eq_empty_iff.mpr fun _ _ h => by simp [Avoid.hit] at h
      rw [this]; simp
    | succ m =>
      let s := univ.filter fun ρ : Fin (m + 1) → α => (k (ρ 0)).hit m (Fin.tail ρ)
      have hsub : (univ.filter fun ρ : Fin (m + 1) → α => (Avoid.next S k).hit (m + 1) ρ)
          ⊆ (univ.filter fun ρ : Fin (m + 1) → α => ρ 0 ∈ S) ∪ s := by
        intro ρ hρ
        have hρ' : ρ 0 ∈ S ∨ (k (ρ 0)).hit m (Fin.tail ρ) := (mem_filter.mp hρ).2
        simp only [s, mem_union, mem_filter, mem_univ, true_and]
        exact hρ'
      have h1 : (univ.filter fun ρ : Fin (m + 1) → α => ρ 0 ∈ S).card * Fintype.card α
          ≤ q * Fintype.card α ^ (m + 1) :=
        le_trans (by convert guess (m + 1) 0 S) (Nat.mul_le_mul_right _ h.1)
      have hfib : ∀ a : α, (s.filter fun ρ => ρ 0 = a).card
          ≤ (univ.filter fun ρ : Fin m → α => (k a).hit m ρ).card := by
        intro a
        refine card_le_card_of_injOn Fin.tail ?_ ?_
        · intro ρ hρ
          have h0 : ρ 0 = a := (mem_filter.mp hρ).2
          have h1 : (k (ρ 0)).hit m (Fin.tail ρ) := (mem_filter.mp (mem_filter.mp hρ).1).2
          have : (k a).hit m (Fin.tail ρ) := h0 ▸ h1
          simpa using this
        · intro ρ hρ ρ' hρ' h
          have e : ρ 0 = ρ' 0 := (mem_filter.mp hρ).2.trans (mem_filter.mp hρ').2.symm
          rw [← Fin.cons_self_tail ρ, ← Fin.cons_self_tail ρ', h, e]
      have h2 : s.card * Fintype.card α ≤ q * m * Fintype.card α ^ (m + 1) := by
        calc s.card * Fintype.card α
            = (∑ a : α, (s.filter fun ρ => ρ 0 = a).card) * Fintype.card α := by
              rw [← card_eq_sum_card_fiberwise (f := fun ρ : Fin (m + 1) → α => ρ 0)
                (fun _ _ => mem_univ _)]
          _ = ∑ a : α, (s.filter fun ρ => ρ 0 = a).card * Fintype.card α := by rw [sum_mul]
          _ ≤ ∑ _a : α, q * m * Fintype.card α ^ m :=
              sum_le_sum fun a _ => (Nat.mul_le_mul_right _ (hfib a)).trans (ih a m (h.2 a))
          _ = q * m * Fintype.card α ^ (m + 1) := by
              simp only [sum_const, card_univ, smul_eq_mul]; ring
      calc _ ≤ ((univ.filter fun ρ : Fin (m + 1) → α => ρ 0 ∈ S) ∪ s).card * Fintype.card α :=
            Nat.mul_le_mul_right _ (card_le_card hsub)
        _ ≤ q * Fintype.card α ^ (m + 1) + q * m * Fintype.card α ^ (m + 1) := by
            refine le_trans (Nat.mul_le_mul_right _ (card_union_le _ _)) ?_
            rw [add_mul]
            exact Nat.add_le_add h1 h2
        _ = q * (m + 1) * Fintype.card α ^ (m + 1) := by ring

#print axioms birthday
#print axioms adaptive_guess
#print axioms guess
#print axioms avoid_count

section collisions
variable {S : Type} [Fintype S]


/-- Sees each value and names the values related to it. -/
def colG (rel : S → Finset S) : ℕ → Guesser S
  | 0 => .done
  | n + 1 => .next fun x => .guess (rel x) (colG rel n)

theorem colG_hit (rel : S → Finset S) (m : ℕ) (f : Fin m → S)
    (h : ∃ i j, i < j ∧ f j ∈ rel (f i)) : (colG rel m).hit m f := by
  induction m with
  | zero => obtain ⟨i, _⟩ := h; exact i.elim0
  | succ m ih =>
    simp only [colG, Guesser.hit]
    obtain ⟨i, j, hij, hr⟩ := h
    have hj : j ≠ 0 := fun e => by rw [e] at hij; exact absurd hij (Fin.not_lt_zero _)
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
    by_cases hi : i = 0
    · left
      rw [hi] at hr
      exact ⟨j', hr⟩
    · right
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      exact ih (Fin.tail f) ⟨i', j', Fin.succ_lt_succ_iff.mp hij, hr⟩

theorem colG_cost (rel : S → Finset S) (c : ℕ) (hc : ∀ x, (rel x).card ≤ c) (n : ℕ) :
    (colG rel n).cost ≤ n * c := by
  induction n with
  | zero => simp [colG, Guesser.cost]
  | succ n ih =>
    simp only [colG, Guesser.cost]
    refine Finset.sup_le fun x _ => ?_
    have := hc x
    have h3 : (n + 1) * c = n * c + c := by ring
    omega


end collisions
