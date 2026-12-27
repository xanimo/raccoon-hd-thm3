/-
From sums of products of a law to counts over uniform draws.

Ω₀ is a finite type of draws, f sends a draw to its output and the law of f is
P c = |{ω | f ω = c}|/|Ω₀|. `prod_law`: over uniform ω : ι → Ω₀ the chance that f ∘ ω lies in E
is Σ_{g ∈ E} Π P (g i). `draw_event`: with the hypotheses of `signer_distance` that chance is
within 2^-74 of Σ_{g ∈ E} Π Q (g i), on both sides.
-/
import Chi

open Finset

noncomputable section

variable {Ω₀ α ι : Type} [Fintype Ω₀] [DecidableEq Ω₀] [DecidableEq α] [Fintype ι]
  [DecidableEq ι]

/-- The law of f on a uniform draw. -/
def law (f : Ω₀ → α) (c : α) : ℝ := ((univ.filter fun ω => f ω = c).card : ℝ) / Fintype.card Ω₀

theorem law_nonneg (f : Ω₀ → α) (c : α) : 0 ≤ law f c := by unfold law; positivity

theorem law_sum [Nonempty Ω₀] (f : Ω₀ → α) (T : Finset α) (hT : ∀ ω, f ω ∈ T) :
    ∑ c ∈ T, law f c = 1 := by
  have h := push_event f T
  have e : (univ.filter fun ω => f ω ∈ T) = univ := by
    ext ω; simp [hT ω]
  rw [e, card_univ, div_self (by exact_mod_cast Fintype.card_ne_zero)] at h
  exact h.symm

/-- Draws are independent: the fibre of f ∘ ω over g is a product of fibres. -/
theorem fibre_pi (f : Ω₀ → α) (g : ι → α) :
    ((univ.filter fun ω : ι → Ω₀ => (fun i => f (ω i)) = g).card : ℝ)
        / Fintype.card (ι → Ω₀)
      = ∏ i, law f (g i) := by
  have e : (univ.filter fun ω : ι → Ω₀ => (fun i => f (ω i)) = g)
      = Fintype.piFinset fun i => univ.filter fun ω₀ => f ω₀ = g i := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [e, Fintype.card_piFinset, Fintype.card_fun]
  unfold law
  rw [prod_div_distrib, prod_const, card_univ]
  push_cast
  rfl

theorem prod_law (f : Ω₀ → α) (E : Finset (ι → α)) :
    ((univ.filter fun ω : ι → Ω₀ => (fun i => f (ω i)) ∈ E).card : ℝ)
        / Fintype.card (ι → Ω₀)
      = ∑ g ∈ E, ∏ i, law f (g i) := by
  rw [push_event (fun ω : ι → Ω₀ => fun i => f (ω i)) E]
  exact sum_congr rfl fun g _ => fibre_pi f g

/-- Every event of the outputs of |ι| uniform draws is within 2^-74 of its ideal chance. -/
theorem draw_event [Nonempty Ω₀] (f : Ω₀ → α) (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20) (E : Finset (ι → α)) :
    |((univ.filter fun ω : ι → Ω₀ => (fun i => f (ω i)) ∈ E).card : ℝ)
          / Fintype.card (ι → Ω₀)
        - ∑ g ∈ E.filter (fun g => g ∈ Fintype.piFinset fun _ : ι => T), ∏ i, Q (g i)|
      ≤ (1 / 2 : ℝ) ^ 74 := by
  set U := Fintype.piFinset fun _ : ι => T with hU
  set E' := E.filter (fun g => g ∈ U) with hE'
  have hin : ∀ ω : ι → Ω₀, (fun i => f (ω i)) ∈ U := fun ω =>
    Fintype.mem_piFinset.mpr fun i => hT (ω i)
  have hsame : (univ.filter fun ω : ι → Ω₀ => (fun i => f (ω i)) ∈ E)
      = univ.filter fun ω : ι → Ω₀ => (fun i => f (ω i)) ∈ E' := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, hE']
    exact ⟨fun h => ⟨h, hin ω⟩, fun h => h.1⟩
  have hsub : E' ⊆ U := fun g hg => (mem_filter.mp hg).2
  have hsubc : U \ E' ⊆ U := sdiff_subset
  have hP1 := law_sum f T hT
  have up := signer_distance (ι := ι) T (law f) Q (fun c _ => law_nonneg f c) hQ hP1 hQ1 hx hk
  have u1 := up E' hsub
  have u2 := up (U \ E') hsubc
  have tot : ∑ g ∈ U, ∏ i, law f (g i) = 1 := by
    rw [hU, sum_pi_prod, hP1, one_pow]
  have totQ : ∑ g ∈ U, ∏ i, Q (g i) ≤ 1 := by
    rw [hU, sum_pi_prod]
    exact pow_le_one₀ (sum_nonneg fun c hc => (hQ c hc).le) hQ1
  have s1 := sum_sdiff (f := fun g : ι → α => ∏ i, law f (g i)) hsub
  have s2 := sum_sdiff (f := fun g : ι → α => ∏ i, Q (g i)) hsub
  rw [hsame, prod_law f E', abs_le]
  constructor <;> linarith

open Classical in
/-- `draw_event` for a property R of the outputs. -/
theorem draw_prop [Nonempty Ω₀] (f : Ω₀ → α) (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20) (R : (ι → α) → Prop) :
    |((univ.filter fun ω : ι → Ω₀ => R fun i => f (ω i)).card : ℝ) / Fintype.card (ι → Ω₀)
        - ∑ g ∈ (Fintype.piFinset fun _ : ι => T).filter R, ∏ i, Q (g i)|
      ≤ (1 / 2 : ℝ) ^ 74 := by
  have h := draw_event f T hT Q hQ hQ1 hx hk ((Fintype.piFinset fun _ : ι => T).filter R)
  have e1 : (univ.filter fun ω : ι → Ω₀ =>
        (fun i => f (ω i)) ∈ (Fintype.piFinset fun _ : ι => T).filter R)
      = univ.filter fun ω : ι → Ω₀ => R fun i => f (ω i) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h => h.2, fun h => ⟨fun i => hT (ω i), h⟩⟩
  have e2 : ((Fintype.piFinset fun _ : ι => T).filter R).filter
        (fun g => g ∈ Fintype.piFinset fun _ : ι => T)
      = (Fintype.piFinset fun _ : ι => T).filter R := by
    ext g
    simp only [mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  rwa [e1, e2] at h

open Classical in
/-- `draw_prop` with other uniform randomness x: the chance over (x, ω) is within 2^-74 of the
average over x of the ideal chance. -/
theorem draw_mix {X : Type} [Fintype X] [Nonempty X] [Nonempty Ω₀] (f : Ω₀ → α)
    (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20) (R : X → (ι → α) → Prop) :
    |((univ.filter fun p : X × (ι → Ω₀) => R p.1 fun i => f (p.2 i)).card : ℝ)
          / (Fintype.card X * Fintype.card (ι → Ω₀))
        - (∑ x : X, ∑ g ∈ (Fintype.piFinset fun _ : ι => T).filter (R x), ∏ i, Q (g i))
          / Fintype.card X|
      ≤ (1 / 2 : ℝ) ^ 74 := by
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
  have e : ((univ.filter fun p : X × (ι → Ω₀) => R p.1 fun i => f (p.2 i)).card : ℝ)
        / (Fintype.card X * Fintype.card (ι → Ω₀))
      - (∑ x : X, ∑ g ∈ (Fintype.piFinset fun _ : ι => T).filter (R x), ∏ i, Q (g i))
        / Fintype.card X
      = (∑ x : X, (((univ.filter fun ω : ι → Ω₀ => R x fun i => f (ω i)).card : ℝ)
            / Fintype.card (ι → Ω₀)
          - ∑ g ∈ (Fintype.piFinset fun _ : ι => T).filter (R x), ∏ i, Q (g i)))
        / Fintype.card X := by
    rw [hfib, sum_sub_distrib, ← sum_div, sub_div, div_div, mul_comm]
  rw [e, abs_div, abs_of_pos hX, div_le_iff₀ hX]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun x _ => draw_prop f T hT Q hQ hQ1 hx hk (R x)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

open Classical in
/-- The chance of R x g with x uniform and the g i independent with weights Q on T. -/
def mixQ {X : Type} [Fintype X] (T : Finset α) (Q : α → ℝ) (R : X → (ι → α) → Prop) : ℝ :=
  (∑ x : X, ∑ g ∈ (Fintype.piFinset fun _ : ι => T).filter (R x), ∏ i, Q (g i))
    / Fintype.card X

open Classical in
/-- `draw_mix` on a type Y that is X × (ι → Ω₀) in some order. -/
theorem draw_via {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Ω₀]
    (e : Y ≃ X × (ι → Ω₀)) (f : Ω₀ → α)
    (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20) (R : X → (ι → α) → Prop) :
    |((univ.filter fun y : Y => R (e y).1 fun i => f ((e y).2 i)).card : ℝ) / Fintype.card Y
        - mixQ T Q R| ≤ (1 / 2 : ℝ) ^ 74 := by
  have h := draw_mix f T hT Q hQ hQ1 hx hk R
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

/-- Two chances each within ε of its ideal have their difference within 2ε. -/
theorem sub_close {a b c d ε : ℝ} (h1 : |a - c| ≤ ε) (h2 : |b - d| ≤ ε) :
    a - b ≤ c - d + 2 * ε := by
  have := abs_le.mp h1
  have := abs_le.mp h2
  linarith

end

#print axioms draw_via
#print axioms prod_law
#print axioms draw_event
#print axioms draw_mix
