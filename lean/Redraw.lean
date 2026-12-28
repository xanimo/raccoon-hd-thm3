/-
The loop that redraws a rejected attempt.

An attempt is a point of Ω and `dec` accepts it as a draw of A or rejects it. A coin of the
loop is R attempts and `firstAcc` is the first accepted one, none if all R are rejected.
`fib_eq`: every draw is the first accepted of the same number of coins. `none_card`: rej^R
coins fail, rej the number of rejected attempts. `loop_runs`: an event of a game whose coins
are ns·P loops has chance at most that of the event with ns·P uniform draws plus
ns·P·(rej/|Ω|)^R, when the two events agree on the coins where every loop accepts.
`rej_grid`: on the grid of `pair_bound` at most a quarter of the box is rejected.
-/
import GridDraw
import Game

open Finset

set_option linter.unusedSectionVars false

noncomputable section

section loop
variable {Ω A : Type} [Fintype Ω] [DecidableEq Ω] [Fintype A] [DecidableEq A]

/-- The first attempt that `dec` accepts. -/
def firstAcc {R : ℕ} (dec : Ω → Option A) (s : Fin R → Ω) : Option A :=
  (List.ofFn s).findSome? dec

theorem findSome_map {α β : Type} (f : α → Option β) (g : β → β) (σ : α → α)
    (h : ∀ z, f (σ z) = (f z).map g) (l : List α) :
    (l.map σ).findSome? f = (l.findSome? f).map g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, h x]
    cases hx : f x with
    | none => simpa using ih
    | some b => simp

theorem firstAcc_map {R : ℕ} (dec : Ω → Option A) (τ : A → A) (σ : Ω → Ω)
    (h : ∀ z, dec (σ z) = (dec z).map τ) (s : Fin R → Ω) :
    firstAcc dec (σ ∘ s) = (firstAcc dec s).map τ := by
  unfold firstAcc
  rw [← List.map_ofFn]
  exact findSome_map dec τ σ h _

theorem firstAcc_none {R : ℕ} (dec : Ω → Option A) (s : Fin R → Ω) :
    firstAcc dec s = none ↔ ∀ i, dec (s i) = none := by
  unfold firstAcc
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h i
    exact h _ ((List.mem_ofFn' s (s i)).mpr ⟨i, rfl⟩)
  · intro h x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' s x).mp hx
    exact h i

theorem emb_inj {dec : Ω → Option A} {emb : A → Ω} (hdec : ∀ z a, dec z = some a ↔ z = emb a) :
    Function.Injective emb := by
  intro a b hab
  have h1 : dec (emb a) = some a := (hdec _ _).mpr rfl
  have h2 : dec (emb a) = some b := (hdec _ _).mpr hab
  rw [h1] at h2
  exact Option.some.inj h2

theorem dec_swap {dec : Ω → Option A} {emb : A → Ω} (hdec : ∀ z a, dec z = some a ↔ z = emb a)
    (a b : A) (z : Ω) :
    dec (Equiv.swap (emb a) (emb b) z) = (dec z).map (Equiv.swap a b) := by
  by_cases h1 : z = emb a
  · subst h1
    rw [Equiv.swap_apply_left, (hdec _ _).mpr rfl, (hdec _ _).mpr rfl]
    simp
  by_cases h2 : z = emb b
  · subst h2
    rw [Equiv.swap_apply_right, (hdec _ _).mpr rfl, (hdec _ _).mpr rfl]
    simp
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  cases hz : dec z with
  | none => rfl
  | some c =>
    have hc := (hdec z c).mp hz
    have c1 : c ≠ a := fun e => h1 (e ▸ hc)
    have c2 : c ≠ b := fun e => h2 (e ▸ hc)
    simp [Equiv.swap_apply_of_ne_of_ne c1 c2]

/-- Every draw is the first accepted attempt of the same number of coins. -/
theorem fib_eq {R : ℕ} {dec : Ω → Option A} {emb : A → Ω}
    (hdec : ∀ z a, dec z = some a ↔ z = emb a) (a b : A) :
    (univ.filter fun s : Fin R → Ω => firstAcc dec s = some a).card
      = (univ.filter fun s : Fin R → Ω => firstAcc dec s = some b).card := by
  have key : ∀ (x y : A) (s : Fin R → Ω), firstAcc dec s = some x →
      firstAcc dec (Equiv.swap (emb x) (emb y) ∘ s) = some y := by
    intro x y s hs
    rw [firstAcc_map dec (Equiv.swap x y) _ (dec_swap hdec x y), hs]
    simp
  refine card_bij (fun s _ => Equiv.swap (emb a) (emb b) ∘ s) ?_ ?_ ?_
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, key a b s (mem_filter.mp hs).2⟩
  · intro s _ t _ h
    exact (Equiv.swap (emb a) (emb b)).injective.comp_left h
  · intro t ht
    refine ⟨Equiv.swap (emb a) (emb b) ∘ t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · have := key b a t (mem_filter.mp ht).2
      rwa [Equiv.swap_comm] at this
    · funext i
      simp

/-- The coins on which every attempt is rejected. -/
theorem none_card {R : ℕ} (dec : Ω → Option A) :
    (univ.filter fun s : Fin R → Ω => firstAcc dec s = none).card
      = (univ.filter fun z : Ω => dec z = none).card ^ R := by
  have e : (univ.filter fun s : Fin R → Ω => firstAcc dec s = none)
      = Fintype.piFinset fun _ : Fin R => univ.filter fun z : Ω => dec z = none := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact firstAcc_none dec s
  rw [e, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

end loop

section lift
variable {J L A : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] [Fintype A]
  [DecidableEq A]

/-- All of a family of partial draws, none if one of them fails. -/
def liftO (Φ : L → Option A) (s : J → L) : Option (J → A) :=
  if h : ∀ j, (Φ (s j)).isSome then some fun j => (Φ (s j)).get (h j) else none

theorem liftO_some (Φ : L → Option A) (s : J → L) (t : J → A) :
    liftO Φ s = some t ↔ ∀ j, Φ (s j) = some (t j) := by
  unfold liftO
  constructor
  · intro h j
    split_ifs at h with hs
    have := Option.some.inj h
    rw [← this]
    simp
  · intro h
    have hs : ∀ j, (Φ (s j)).isSome := fun j => by rw [h j]; rfl
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    congr 1
    funext j
    simp [h j]

theorem liftO_ne_none (Φ : L → Option A) (s : J → L) :
    liftO Φ s ≠ none ↔ ∀ j, Φ (s j) ≠ none := by
  unfold liftO
  constructor
  · intro h j
    split_ifs at h with hs
    · exact Option.isSome_iff_ne_none.mp (hs j)
    · exact absurd rfl h
  · intro h
    rw [dite_eq_left_of_eq_true (eq_true fun j => Option.isSome_iff_ne_none.mpr (h j))]
    simp

theorem liftO_fib (Φ : L → Option A) (K : ℕ)
    (hK : ∀ a, (univ.filter fun l : L => Φ l = some a).card = K) (t : J → A) :
    (univ.filter fun s : J → L => liftO Φ s = some t).card = K ^ Fintype.card J := by
  have e : (univ.filter fun s : J → L => liftO Φ s = some t)
      = Fintype.piFinset fun j : J => univ.filter fun l : L => Φ l = some (t j) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact liftO_some Φ s t
  rw [e, Fintype.card_piFinset, prod_congr rfl fun j _ => hK (t j), prod_const, card_univ]

theorem liftO_good (Φ : L → Option A) :
    (univ.filter fun s : J → L => liftO Φ s ≠ none).card
      = (univ.filter fun l : L => Φ l ≠ none).card ^ Fintype.card J := by
  have e : (univ.filter fun s : J → L => liftO Φ s ≠ none)
      = Fintype.piFinset fun _ : J => univ.filter fun l : L => Φ l ≠ none := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact liftO_ne_none Φ s
  rw [e, Fintype.card_piFinset, prod_const, card_univ]

/-- With equal fibres K, K·|A| coins succeed. -/
theorem fib_total (Φ : L → Option A) (K : ℕ)
    (hK : ∀ a, (univ.filter fun l : L => Φ l = some a).card = K) :
    (univ.filter fun l : L => Φ l ≠ none).card = K * Fintype.card A := by
  have e : (univ.filter fun l : L => Φ l ≠ none)
      = (univ : Finset A).biUnion fun a => univ.filter fun l : L => Φ l = some a := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact Option.ne_none_iff_exists'
  rw [e, card_biUnion]
  · rw [sum_congr rfl fun a _ => hK a, sum_const, card_univ, smul_eq_mul, mul_comm]
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro l h1 h2
    rw [mem_filter] at h1 h2
    exact hab (Option.some.inj (h1.2.symm.trans h2.2))

end lift

section runs
open Classical

variable {Q C Ω0 Sd L A : Type} [Fintype Q] [Fintype C] [Fintype Ω0] [Fintype Sd] [Fintype L]
  [Nonempty L] [Fintype A] {ns P : ℕ}

theorem ratio_aux {c' c K X CL CA F : ℝ} (hc0 : 0 ≤ c) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hCA : 0 ≤ CA) (hF : 0 ≤ F) (h1 : c' ≤ K * c + X * F) (h2 : K * CA + F = CL)
    (hc : c ≤ X * CA) : c' / (X * CL) ≤ c / (X * CA) + F / CL := by
  have hCL : 0 ≤ CL := by rw [← h2]; positivity
  have hR : 0 ≤ c / (X * CA) + F / CL := by positivity
  rcases eq_or_lt_of_le (mul_nonneg hX hCL) with h0 | hpos
  · rw [← h0, div_zero]; exact hR
  have hXp : 0 < X := by
    rcases eq_or_lt_of_le hX with h | h
    · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
    · exact h
  have hCLp : 0 < CL := by
    rcases eq_or_lt_of_le hCL with h | h
    · rw [← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl _)
    · exact h
  have s1 : c' / (X * CL) ≤ K * c / (X * CL) + F / CL := by
    have e : K * c / (X * CL) + F / CL = (K * c + X * F) / (X * CL) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h1 hpos.le
  refine s1.trans (add_le_add ?_ le_rfl)
  rcases eq_or_lt_of_le hCA with h | hCAp
  · have z : c = 0 := le_antisymm (by rw [← h, mul_zero] at hc; exact hc) hc0
    rw [z]; simp
  · rw [div_le_div_iff₀ hpos (mul_pos hXp hCAp)]
    have le : K * CA ≤ CL := by linarith
    calc K * c * (X * CA) = c * X * (K * CA) := by ring
      _ ≤ c * X * CL := mul_le_mul_of_nonneg_left le (mul_nonneg hc0 hX)
      _ = c * (X * CL) := by ring

/-- An event of a game with ns·P loops against the event with ns·P uniform draws. -/
theorem loop_runs (Φ : L → Option A) (K : ℕ)
    (hK : ∀ a, (univ.filter fun l : L => Φ l = some a).card = K)
    (Pr : (Q → C) × ((Ω0 × (Fin ns → Fin P → A)) × Sd) → Prop)
    (Pr' : (Q → C) × ((Ω0 × (Fin ns → Fin P → L)) × Sd) → Prop)
    (hP : ∀ H ω c' c sd, (∀ i j, Φ (c' i j) = some (c i j)) →
      Pr' (H, ((ω, c'), sd)) → Pr (H, ((ω, c), sd))) :
    (countRuns Pr' : ℝ) / allRuns Q C ((Ω0 × (Fin ns → Fin P → L)) × Sd)
      ≤ (countRuns Pr : ℝ) / allRuns Q C ((Ω0 × (Fin ns → Fin P → A)) × Sd)
        + ((ns * P : ℕ) : ℝ)
          * (((univ.filter fun l : L => Φ l = none).card : ℝ) / Fintype.card L) := by
  set Φ2 : (Fin ns → Fin P → L) → Option (Fin ns → Fin P → A) := liftO (liftO Φ) with hΦ2
  have hK1 : ∀ t : Fin P → A, (univ.filter fun s : Fin P → L => liftO Φ s = some t).card
      = K ^ P := fun t => by
    have h := liftO_fib (J := Fin P) Φ K hK t
    rwa [Fintype.card_fin] at h
  have hK2 : ∀ t, (univ.filter fun s : Fin ns → Fin P → L => Φ2 s = some t).card
      = (K ^ P) ^ ns := fun t => by
    have h := liftO_fib (J := Fin ns) (liftO Φ) (K ^ P) hK1 t
    rwa [Fintype.card_fin] at h
  have hG2 : (univ.filter fun s : Fin ns → Fin P → L => Φ2 s ≠ none).card
      = (K ^ P) ^ ns * Fintype.card (Fin ns → Fin P → A) := fib_total Φ2 _ hK2
  have hG2' : (univ.filter fun s : Fin ns → Fin P → L => Φ2 s ≠ none).card
      = ((univ.filter fun l : L => Φ l ≠ none).card ^ P) ^ ns := by
    have a := liftO_good (J := Fin ns) (liftO (J := Fin P) Φ)
    have b := liftO_good (J := Fin P) Φ
    rw [Fintype.card_fin] at a b
    rw [← b]
    exact a
  set F2 := (univ.filter fun s : Fin ns → Fin P → L => Φ2 s = none).card with hF2
  have hsplit : F2 + (univ.filter fun s : Fin ns → Fin P → L => Φ2 s ≠ none).card
      = Fintype.card (Fin ns → Fin P → L) :=
    card_filter_add_card_filter_not (s := univ) fun s : Fin ns → Fin P → L => Φ2 s = none
  let Ψ : (Q → C) × ((Ω0 × (Fin ns → Fin P → L)) × Sd)
      → Option ((Q → C) × ((Ω0 × (Fin ns → Fin P → A)) × Sd)) :=
    fun p => (Φ2 p.2.1.2).map fun c => (p.1, ((p.2.1.1, c), p.2.2))
  set S' := (univ : Finset ((Q → C) × ((Ω0 × (Fin ns → Fin P → L)) × Sd))).filter Pr' with hS'
  set S := (univ : Finset ((Q → C) × ((Ω0 × (Fin ns → Fin P → A)) × Sd))).filter Pr with hS
  set X := Fintype.card (Q → C) * Fintype.card Ω0 * Fintype.card Sd with hX
  have hbad : (S'.filter fun p => Φ2 p.2.1.2 = none).card ≤ X * F2 := by
    have e : (univ.filter fun p : (Q → C) × ((Ω0 × (Fin ns → Fin P → L)) × Sd) =>
        Φ2 p.2.1.2 = none)
        = (univ : Finset (Q → C)) ×ˢ (((univ : Finset Ω0)
          ×ˢ (univ.filter fun s : Fin ns → Fin P → L => Φ2 s = none)) ×ˢ (univ : Finset Sd)) := by
      ext p
      simp
    have c : (univ.filter fun p : (Q → C) × ((Ω0 × (Fin ns → Fin P → L)) × Sd) =>
        Φ2 p.2.1.2 = none).card = X * F2 := by
      rw [e, card_product, card_product, card_product, card_univ, card_univ, card_univ, hX]
      ring
    rw [← c]
    exact card_le_card fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  have hgood : (S'.filter fun p => ¬ Φ2 p.2.1.2 = none).card ≤ (K ^ P) ^ ns * S.card := by
    have ci : (S.image some).card = S.card :=
      card_image_of_injective _ (Option.some_injective _)
    rw [← ci]
    refine card_le_mul_card_image_of_maps_to (f := Ψ) ?_ _ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hp2
      refine mem_image.mpr ⟨(p.1, ((p.2.1.1, c), p.2.2)), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · refine hP p.1 p.2.1.1 p.2.1.2 c p.2.2 (fun i j => ?_) (mem_filter.mp hp1).2
        exact (liftO_some Φ _ _).mp ((liftO_some (liftO Φ) _ _).mp hc i) j
      · show some _ = (Φ2 p.2.1.2).map _
        rw [hc]
        rfl
    · intro b hb
      obtain ⟨y, -, rfl⟩ := mem_image.mp hb
      rw [← hK2 y.2.1.2]
      refine card_le_card_of_injOn (fun p => p.2.1.2) ?_ ?_
      · intro p hp
        have hy : Ψ p = some y := (mem_filter.mp hp).2
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hy
        exact mem_filter.mpr ⟨mem_univ _, hc⟩
      · intro p hp p' hp' hpp
        have hy : Ψ p = some y := (mem_filter.mp hp).2
        have hy' : Ψ p' = some y := (mem_filter.mp hp').2
        obtain ⟨c, hc, e1⟩ := Option.map_eq_some_iff.mp hy
        obtain ⟨c', hc', e2⟩ := Option.map_eq_some_iff.mp hy'
        have e := e1.trans e2.symm
        simp only [Prod.mk.injEq] at e
        obtain ⟨a1, ⟨a2, -⟩, a3⟩ := e
        exact Prod.ext a1 (Prod.ext (Prod.ext a2 hpp) a3)
  have hcount : S'.card ≤ (K ^ P) ^ ns * S.card + X * F2 := by
    have h := card_filter_add_card_filter_not (s := S') fun p => Φ2 p.2.1.2 = none
    omega
  have e1 : countRuns Pr' = S'.card := by
    unfold countRuns
    exact Fintype.card_of_subtype S' fun p => by simp [hS']
  have e2 : countRuns Pr = S.card := by
    unfold countRuns
    exact Fintype.card_of_subtype S fun p => by simp [hS]
  have a1 : (allRuns Q C ((Ω0 × (Fin ns → Fin P → L)) × Sd) : ℝ)
      = (X : ℝ) * (Fintype.card (Fin ns → Fin P → L) : ℝ) := by
    unfold allRuns
    rw [hX, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  have a2 : (allRuns Q C ((Ω0 × (Fin ns → Fin P → A)) × Sd) : ℝ)
      = (X : ℝ) * (Fintype.card (Fin ns → Fin P → A) : ℝ) := by
    unfold allRuns
    rw [hX, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  have hSle : (S.card : ℝ) ≤ (X : ℝ) * (Fintype.card (Fin ns → Fin P → A) : ℝ) := by
    rw [← a2]
    unfold allRuns
    exact_mod_cast card_le_univ S
  have h2 : (((K ^ P) ^ ns : ℕ) : ℝ) * (Fintype.card (Fin ns → Fin P → A) : ℝ) + (F2 : ℝ)
      = (Fintype.card (Fin ns → Fin P → L) : ℝ) := by
    rw [← hsplit, hG2]
    push_cast
    ring
  have main := ratio_aux (c' := (S'.card : ℝ)) (c := (S.card : ℝ))
    (K := (((K ^ P) ^ ns : ℕ) : ℝ)) (X := (X : ℝ))
    (CL := (Fintype.card (Fin ns → Fin P → L) : ℝ))
    (CA := (Fintype.card (Fin ns → Fin P → A) : ℝ)) (F := (F2 : ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast hcount) h2 hSle
  rw [e1, e2, a1, a2]
  refine main.trans (add_le_add le_rfl ?_)
  have hL : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hFG : ((univ.filter fun l : L => Φ l = none).card : ℝ)
      + ((univ.filter fun l : L => Φ l ≠ none).card : ℝ) = Fintype.card L := by
    exact_mod_cast card_filter_add_card_filter_not (s := univ) fun l : L => Φ l = none
  set ρ := ((univ.filter fun l : L => Φ l = none).card : ℝ) / Fintype.card L with hρ
  have hg : ((univ.filter fun l : L => Φ l ≠ none).card : ℝ) / Fintype.card L = 1 - ρ := by
    rw [hρ]
    field_simp
    linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hL]
    have : (0 : ℝ) ≤ ((univ.filter fun l : L => Φ l ≠ none).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hCL : (Fintype.card (Fin ns → Fin P → L) : ℝ) = ((Fintype.card L : ℝ) ^ P) ^ ns := by
    simp
  have hF2r : (F2 : ℝ) = ((Fintype.card L : ℝ) ^ P) ^ ns
      - (((univ.filter fun l : L => Φ l ≠ none).card : ℝ) ^ P) ^ ns := by
    have h := hsplit
    rw [hG2'] at h
    have h' : (F2 : ℝ) + (((univ.filter fun l : L => Φ l ≠ none).card : ℝ) ^ P) ^ ns
        = (Fintype.card (Fin ns → Fin P → L) : ℝ) := by exact_mod_cast h
    rw [hCL] at h'
    linarith
  have hfrac : (F2 : ℝ) / (Fintype.card (Fin ns → Fin P → L) : ℝ) = 1 - (1 - ρ) ^ (P * ns) := by
    rw [hCL, hF2r, sub_div, div_self (by positivity), ← div_pow, ← div_pow, hg, pow_mul]
  rw [hfrac]
  have bern := one_add_mul_le_pow (a := -ρ) (by linarith) (P * ns)
  have e3 : (1 : ℝ) + -ρ = 1 - ρ := by ring
  rw [e3] at bern
  push_cast at bern ⊢
  nlinarith [bern]

end runs

section grid
open Classical

/-- An attempt of the sampler is a point of the box. -/
abbrev Box (N : ℕ) : Type := ↥(box N)

/-- The grid points of the punctured disc are accepted. -/
def decG (h : ℝ) (N : ℕ) (z : Box N) : Option (Pts h N) :=
  if hz : z.1 ∈ discPts h N then some ⟨z.1, hz⟩ else none

def embG (h : ℝ) (N : ℕ) (a : Pts h N) : Box N := ⟨a.1, (mem_filter.mp a.2).1⟩

theorem decG_iff (h : ℝ) (N : ℕ) (z : Box N) (a : Pts h N) :
    decG h N z = some a ↔ z = embG h N a := by
  unfold decG embG
  constructor
  · intro hz
    split_ifs at hz with hm
    have e := Option.some.inj hz
    apply Subtype.ext
    rw [← e]
  · rintro rfl
    simp

/-- The output of the loop, d if all R attempts are rejected. -/
def outL (h : ℝ) (N : ℕ) (out : ℤ × ℤ → ℤ × ℤ) (d : ℤ × ℤ) {R : ℕ} (s : Fin R → Box N) :
    ℤ × ℤ :=
  ((firstAcc (decG h N) s).map fun a => out a.1).getD d

theorem card_Box (N : ℕ) : Fintype.card (Box N) = 2 * N * (2 * N) := by
  rw [Fintype.card_coe]
  unfold _root_.box
  rw [card_product, Int.card_Ico]
  have e : ((N : ℤ) - -(N : ℤ)).toNat = 2 * N := by omega
  rw [e]

/-- At most a quarter of the box is rejected. -/
theorem rej_grid {h : ℝ} {N : ℕ} (hh : 0 < h) (hh6 : h ≤ 1 / 1000000) (hN : (N : ℝ) * h = 1) :
    ((univ.filter fun z : Box N => decG h N z = none).card : ℝ) / Fintype.card (Box N)
      ≤ 1 / 4 := by
  have hK : ∀ a, (univ.filter fun z : Box N => decG h N z = some a).card = 1 := by
    intro a
    have e : (univ.filter fun z : Box N => decG h N z = some a) = {embG h N a} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact decG_iff h N z a
    rw [e, card_singleton]
  have hG := fib_total (decG h N) 1 hK
  rw [one_mul, card_Pts] at hG
  have hs := card_filter_add_card_filter_not (s := univ) fun z : Box N => decG h N z = none
  rw [hG, card_univ, card_Box] at hs
  have hsr : ((univ.filter fun z : Box N => decG h N z = none).card : ℝ) + nDisc h N
      = 2 * N * (2 * N) := by exact_mod_cast hs
  obtain ⟨ε, hε, hεb⟩ := eps_exists hh hh6 hN
  have hNp : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at hN; norm_num at hN
    · exact_mod_cast h0
  have hpi := Real.pi_gt_d2
  have hε1 : -(11 / 1000000 : ℝ) ≤ ε := by
    have := (abs_le.mp hεb).1
    linarith
  have h3 : (3 : ℝ) ≤ nDisc h N * h ^ 2 := by
    rw [hε]
    nlinarith
  have hN2 : ((N : ℝ) * h) ^ 2 = 1 := by rw [hN]; norm_num
  have h3N : (3 : ℝ) * (N : ℝ) ^ 2 ≤ nDisc h N := by
    have : (nDisc h N : ℝ) = nDisc h N * h ^ 2 * (N : ℝ) ^ 2 := by
      have e : (nDisc h N : ℝ) * h ^ 2 * (N : ℝ) ^ 2 = nDisc h N * ((N : ℝ) * h) ^ 2 := by ring
      rw [e, hN2, mul_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  rw [card_Box, div_le_iff₀ (by push_cast; positivity)]
  push_cast
  nlinarith

theorem loop_frac {h : ℝ} {N : ℕ} (hh : 0 < h) (hh6 : h ≤ 1 / 1000000) (hN : (N : ℝ) * h = 1)
    (R : ℕ) :
    ((univ.filter fun s : Fin R → Box N => firstAcc (decG h N) s = none).card : ℝ)
        / Fintype.card (Fin R → Box N)
      ≤ (1 / 4 : ℝ) ^ R := by
  rw [none_card, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [← div_pow]
  exact pow_le_pow_left₀ (by positivity) (rej_grid hh hh6 hN) R

end grid

end
