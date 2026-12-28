/-
`draw_via` on one side, with the added term scaled by the root of the ideal chance.

`draw_prop_sharp` is `signer_sharp` for uniform draws, `draw_mix_sharp` averages it over other
randomness, where the root of the average bounds the average of the roots, and
`draw_via_sharp` is the chance over a type that is X × (ι → Ω₀) in some order:
at most mixQ + 2^-73·√mixQ, which is `sharp mixQ`.
-/
import Draw
import ChiSharp

open Finset

noncomputable section

/-- An ideal chance with the cost of the sampler added: x + 2^-73·√x. -/
@[irreducible] def sharp (x : ℝ) : ℝ := x + (1 / 2 : ℝ) ^ 73 * Real.sqrt x

theorem sharp_mono {x y : ℝ} (h : x ≤ y) : sharp x ≤ sharp y := by
  unfold sharp
  exact add_le_add h (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity))

theorem sharp_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ sharp x := by
  unfold sharp
  exact add_nonneg h (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

variable {Ω₀ α ι : Type} [Fintype Ω₀] [DecidableEq Ω₀] [DecidableEq α] [Fintype ι]
  [DecidableEq ι]

open Classical in
theorem draw_prop_sharp [Nonempty Ω₀] (f : Ω₀ → α) (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20) (R : (ι → α) → Prop) :
    ((univ.filter fun ω : ι → Ω₀ => R fun i => f (ω i)).card : ℝ) / Fintype.card (ι → Ω₀)
      ≤ sharp (∑ g ∈ (Fintype.piFinset fun _ : ι => T).filter R, ∏ i, Q (g i)) := by
  unfold sharp
  have h := signer_sharp (ι := ι) T (law f) Q hQ (law_sum f T hT) hQ1 hx hk
    ((Fintype.piFinset fun _ : ι => T).filter R) (filter_subset _ _)
  have e1 : (univ.filter fun ω : ι → Ω₀ =>
        (fun i => f (ω i)) ∈ (Fintype.piFinset fun _ : ι => T).filter R)
      = univ.filter fun ω : ι → Ω₀ => R fun i => f (ω i) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h => h.2, fun h => ⟨fun i => hT (ω i), h⟩⟩
  rw [← prod_law f, e1] at h
  exact h

/-- The average of roots is at most the root of the average. -/
theorem avg_sqrt_le {X : Type} [Fintype X] [Nonempty X] (s : X → ℝ) (hs : ∀ x, 0 ≤ s x) :
    (∑ x, Real.sqrt (s x)) / Fintype.card X ≤ Real.sqrt ((∑ x, s x) / Fintype.card X) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (s x)) (fun _ : X => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at hcs
  have e : ∑ x, Real.sqrt (s x) ^ 2 = ∑ x, s x :=
    sum_congr rfl fun x _ => Real.sq_sqrt (hs x)
  rw [e] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_div_iff₀ (by positivity) hX]
  nlinarith [hcs, hX, sum_nonneg fun x (_ : x ∈ univ) => hs x]

open Classical in
theorem draw_mix_sharp {X : Type} [Fintype X] [Nonempty X] [Nonempty Ω₀] (f : Ω₀ → α)
    (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20) (R : X → (ι → α) → Prop) :
    ((univ.filter fun p : X × (ι → Ω₀) => R p.1 fun i => f (p.2 i)).card : ℝ)
          / (Fintype.card X * Fintype.card (ι → Ω₀))
      ≤ sharp (mixQ T Q R) := by
  unfold sharp
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hfib : ((univ.filter fun p : X × (ι → Ω₀) => R p.1 fun i => f (p.2 i)).card : ℝ)
      = ∑ x : X, ((univ.filter fun ω : ι → Ω₀ => R x fun i => f (ω i)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_image_of_injective (univ.filter fun ω : ι → Ω₀ => R x fun i => f (ω i))
      (Prod.mk_right_injective x)]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hR, rfl⟩
      exact ⟨p.2, hR, rfl⟩
    · rintro ⟨ω, hR, rfl⟩
      exact ⟨hR, rfl⟩
  set S : X → ℝ := fun x => ∑ g ∈ (Fintype.piFinset fun _ : ι => T).filter (R x), ∏ i, Q (g i)
    with hS
  have hS0 : ∀ x, 0 ≤ S x := fun x => sum_nonneg fun g hg =>
    prod_nonneg fun i _ => (hQ _ (Fintype.mem_piFinset.mp (mem_filter.mp hg).1 i)).le
  have h1 : ((univ.filter fun p : X × (ι → Ω₀) => R p.1 fun i => f (p.2 i)).card : ℝ)
        / (Fintype.card X * Fintype.card (ι → Ω₀))
      = (∑ x : X, ((univ.filter fun ω : ι → Ω₀ => R x fun i => f (ω i)).card : ℝ)
          / Fintype.card (ι → Ω₀)) / Fintype.card X := by
    rw [hfib, ← sum_div, div_div, mul_comm]
  have h2 : (∑ x : X, ((univ.filter fun ω : ι → Ω₀ => R x fun i => f (ω i)).card : ℝ)
        / Fintype.card (ι → Ω₀)) / Fintype.card X
      ≤ (∑ x : X, (S x + (1 / 2 : ℝ) ^ 73 * Real.sqrt (S x))) / Fintype.card X :=
    div_le_div_of_nonneg_right
      (sum_le_sum fun x _ => by
        have := draw_prop_sharp f T hT Q hQ hQ1 hx hk (R x)
        unfold sharp at this
        exact this) hX.le
  have h3 := avg_sqrt_le S hS0
  have e : mixQ T Q R = (∑ x, S x) / Fintype.card X := rfl
  rw [h1, e]
  refine h2.trans ?_
  rw [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 73 := by positivity
  nlinarith [h3]

open Classical in
theorem draw_via_sharp {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Ω₀]
    (e : Y ≃ X × (ι → Ω₀)) (f : Ω₀ → α)
    (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20) (R : X → (ι → α) → Prop) :
    ((univ.filter fun y : Y => R (e y).1 fun i => f ((e y).2 i)).card : ℝ) / Fintype.card Y
      ≤ sharp (mixQ T Q R) := by
  unfold sharp
  have h := draw_mix_sharp f T hT Q hQ hQ1 hx hk R
  unfold sharp at h
  have e1 : (univ.filter fun y : Y => R (e y).1 fun i => f ((e y).2 i)).card
      = (univ.filter fun p : X × (ι → Ω₀) => R p.1 fun i => f (p.2 i)).card := by
    rw [← card_map e.toEmbedding]
    congr 1
    ext p
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hp
      exact ⟨e.symm p, by simpa using hp, by simp⟩
  have e2 : (Fintype.card Y : ℝ) = Fintype.card X * Fintype.card (ι → Ω₀) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    push_cast
    rfl
  rw [e1, e2]
  exact h

end

#print axioms draw_via_sharp
