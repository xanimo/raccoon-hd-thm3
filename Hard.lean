/-
Hardened derivation in the random oracle model.

A seed node holds a secret κ and everything it makes is the hash at a point that holds κ: its
key material, its chain code and each hardened child. `xs κ ω' i` are those points, for i in ι.
The game is a tree `b ω' ys` that is given the values ys at the points and asks the hash, with
the adversary and the rest of the challenger inside it. In the real game ys i is H at the i-th
point. In the ideal game ys is uniform and independent of H and of κ, so each thing made from
κ is an independent uniform value and a hardened child is a seed node of its own.

`hard_many` is the step for any points that are distinct: real wins ≤ ideal wins + the runs
in which the tree asks one of the points. `HA.hits_card` bounds the κ whose points a run of q
queries asks by q, when a point determines its κ, and `hard_seed` puts them together:
Pr[real wins] ≤ Pr[ideal wins] + q/|K|.
-/
import Lazy
import Game

open Finset Classical

variable {Q C Out : Type}

/-- x is asked in the run with oracle H. -/
def HA.hits (x : Q) : HA Q C Out → (Q → C) → Prop
  | .done _, _ => False
  | .ask y k, H => y = x ∨ (k (H y)).hits x H

/-- Two oracles that differ only at points the run does not ask give the same run. -/
theorem HA.trF_congr (a : HA Q C Out) (H H' : Q → C) (h : ∀ z, H' z ≠ H z → ¬ a.hits z H) :
    a.trF H' = a.trF H := by
  induction a with
  | done o => rfl
  | ask y k ih =>
    have hy : H' y = H y := by
      by_contra hne
      exact h y hne (Or.inl rfl)
    simp only [HA.trF, hy]
    rw [ih (H y) fun z hz hh => h z hz (Or.inr hh)]

/-- H with the values ys at the points xs. -/
noncomputable def ovrK {ι : Type} (H : Q → C) (xs : ι → Q) (ys : ι → C) (z : Q) : C :=
  if h : ∃ i, xs i = z then ys h.choose else H z

theorem ovrK_at {ι : Type} (H : Q → C) (xs : ι → Q) (hx : Function.Injective xs) (ys : ι → C)
    (i : ι) : ovrK H xs ys (xs i) = ys i := by
  have h : ∃ j, xs j = xs i := ⟨i, rfl⟩
  simp only [ovrK, h, ↓reduceDIte]
  exact congrArg ys (hx h.choose_spec)

theorem ovrK_back {ι : Type} (H : Q → C) (xs : ι → Q) (ys : ι → C) :
    ovrK (ovrK H xs ys) xs (fun i => H (xs i)) = H := by
  funext z
  by_cases h : ∃ i, xs i = z
  · simp only [ovrK, h, ↓reduceDIte]
    exact congrArg H h.choose_spec
  · simp only [ovrK, h, ↓reduceDIte]

theorem ovrK_ne {ι : Type} (H : Q → C) (xs : ι → Q) (ys : ι → C) (z : Q)
    (h : ovrK H xs ys z ≠ H z) : ∃ i, xs i = z := by
  by_contra hc
  apply h
  simp only [ovrK, hc, ↓reduceDIte]

/-- The κ one of whose points a run of at most q queries asks number at most q, when a point
determines its κ. -/
theorem HA.hits_card {K ι : Type} [Fintype K] (b : HA Q C Out) (H : Q → C) (pt : K → ι → Q)
    (hpt : ∀ κ κ' i j, pt κ i = pt κ' j → κ = κ') (q : ℕ) (hq : b.fitsQ q) :
    (univ.filter fun κ : K => ∃ i, b.hits (pt κ i) H).card ≤ q := by
  induction b generalizing q with
  | done o => simp [HA.hits]
  | ask y k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      have hsub : (univ.filter fun κ : K => ∃ i, (HA.ask y k).hits (pt κ i) H)
          ⊆ (univ.filter fun κ : K => ∃ i, pt κ i = y)
            ∪ (univ.filter fun κ : K => ∃ i, (k (H y)).hits (pt κ i) H) := by
        intro κ hκ
        obtain ⟨i, hi⟩ := (mem_filter.mp hκ).2
        have hi' : y = pt κ i ∨ (k (H y)).hits (pt κ i) H := hi
        rcases hi' with hi' | hi'
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, i, hi'.symm⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi'⟩)
      have h1 : (univ.filter fun κ : K => ∃ i, pt κ i = y).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun κ hκ κ' hκ' => ?_
        obtain ⟨i, hi⟩ := (mem_filter.mp hκ).2
        obtain ⟨j, hj⟩ := (mem_filter.mp hκ').2
        exact hpt κ κ' i j (hi.trans hj.symm)
      have h2 := ih (H y) q (hq _)
      have h3 := Finset.card_le_card hsub
      have h4 := Finset.card_union_le (univ.filter fun κ : K => ∃ i, pt κ i = y)
        (univ.filter fun κ : K => ∃ i, (k (H y)).hits (pt κ i) H)
      omega

section count
variable {Ω ι : Type} [Fintype Q] [Fintype C] [Fintype Ω] [Fintype ι]

/-- Real wins ≤ ideal wins + runs that ask a point. In the real game the tree is given H at
the points xs ω, in the ideal game values ys that are uniform and independent of H. -/
theorem hard_many (xs : Ω → ι → Q) (hx : ∀ ω, Function.Injective (xs ω))
    (a : Ω → (ι → C) → HA Q C Out) (win : Ω → Out → Prop) :
    Fintype.card {p : (Q → C) × Ω // win p.2 ((a p.2 fun i => p.1 (xs p.2 i)).trF p.1).2}
        * Fintype.card (ι → C)
      ≤ Fintype.card {p : (Q → C) × (Ω × (ι → C)) // win p.2.1 ((a p.2.1 p.2.2).trF p.1).2}
        + Fintype.card {p : (Q → C) × (Ω × (ι → C)) //
            ∃ i, (a p.2.1 p.2.2).hits (xs p.2.1 i) p.1} := by
  let A := (univ : Finset ((Q → C) × (Ω × (ι → C)))).filter
    fun p => win p.2.1 ((a p.2.1 fun i => p.1 (xs p.2.1 i)).trF p.1).2
  let B1 := (univ : Finset ((Q → C) × (Ω × (ι → C)))).filter
    fun p => win p.2.1 ((a p.2.1 p.2.2).trF p.1).2
  let B2 := (univ : Finset ((Q → C) × (Ω × (ι → C)))).filter
    fun p => ∃ i, (a p.2.1 p.2.2).hits (xs p.2.1 i) p.1
  have hA : Fintype.card {p : (Q → C) × Ω //
      win p.2 ((a p.2 fun i => p.1 (xs p.2 i)).trF p.1).2} * Fintype.card (ι → C) = A.card := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_congr
      { toFun := fun r => (⟨(r.1.1.1, (r.1.1.2, r.2)), r.1.2⟩ : {p : (Q → C) × (Ω × (ι → C)) //
          win p.2.1 ((a p.2.1 fun i => p.1 (xs p.2.1 i)).trF p.1).2})
        invFun := fun p => (⟨(p.1.1, p.1.2.1), p.2⟩, p.1.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (Fintype.card_subtype _)
  let f : (Q → C) × (Ω × (ι → C)) → (Q → C) × (Ω × (ι → C)) := fun p =>
    (ovrK p.1 (xs p.2.1) p.2.2, (p.2.1, fun i => p.1 (xs p.2.1 i)))
  have hf : Function.Involutive f := by
    rintro ⟨H, ω, ys⟩
    exact Prod.ext (ovrK_back _ _ _)
      (Prod.ext rfl (funext fun i => ovrK_at _ _ (hx ω) _ i))
  have hmaps : ∀ p ∈ A, f p ∈ B1 ∪ B2 := by
    rintro ⟨H, ω, ys⟩ hp
    have hw : win ω ((a ω fun i => H (xs ω i)).trF H).2 := (mem_filter.mp hp).2
    by_cases hh : ∃ i, (a ω fun i => H (xs ω i)).hits (xs ω i) (ovrK H (xs ω) ys)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hh⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      show win ω ((a ω fun i => H (xs ω i)).trF (ovrK H (xs ω) ys)).2
      have e := HA.trF_congr (a ω fun i => H (xs ω i)) (ovrK H (xs ω) ys)
        (ovrK (ovrK H (xs ω) ys) (xs ω) (fun i => H (xs ω i)))
        (fun z hz hh' => hh (by
          obtain ⟨i, hi⟩ := ovrK_ne _ _ _ _ hz
          exact ⟨i, by rw [hi]; exact hh'⟩))
      rw [ovrK_back] at e
      rw [← e]
      exact hw
  rw [hA, Fintype.card_subtype, Fintype.card_subtype]
  exact le_trans (Finset.card_le_card_of_injOn f hmaps hf.injective.injOn)
    (Finset.card_union_le _ _)

/-- Hardened derivation from a seed node. κ is uniform, the tree does not depend on it, and a
point determines its κ. The real game is won at most as often as the ideal one, in which the
values made from κ are uniform and independent, plus q/|K| for q hash queries. -/
theorem hard_seed {Ω' K : Type} [Fintype Ω'] [Fintype K] (xs : K → Ω' → ι → Q)
    (hx : ∀ κ ω', Function.Injective (xs κ ω'))
    (hpt : ∀ ω' κ κ' i j, xs κ ω' i = xs κ' ω' j → κ = κ')
    (b : Ω' → (ι → C) → HA Q C Out) (win : Ω' × K → Out → Prop) (q : ℕ)
    (hq : ∀ ω' ys, (b ω' ys).fitsQ q) :
    Fintype.card {p : (Q → C) × (Ω' × K) //
          win p.2 ((b p.2.1 fun i => p.1 (xs p.2.2 p.2.1 i)).trF p.1).2}
        * Fintype.card (ι → C)
      ≤ Fintype.card {p : (Q → C) × ((Ω' × K) × (ι → C)) //
          win p.2.1 ((b p.2.1.1 p.2.2).trF p.1).2}
        + Fintype.card ((Q → C) × (Ω' × (ι → C))) * q := by
  refine le_trans (hard_many (fun ω : Ω' × K => xs ω.2 ω.1) (fun ω => hx ω.2 ω.1)
    (fun ω => b ω.1) win) (Nat.add_le_add_left ?_ _)
  have h := fiber_count (Q := Q) (C := C) (Ω' := Ω' × (ι → C)) (T := K)
    (fun p => ∃ i, (b p.2.1.1 p.2.1.2).hits (xs p.2.2 p.2.1.1 i) p.1) q 1
    (fun G ω' => by
      rw [mul_one]
      exact HA.hits_card (b ω'.1 ω'.2) G (fun κ => xs κ ω'.1) (hpt ω'.1) q (hq _ _))
  rw [mul_one] at h
  have e : {p : (Q → C) × ((Ω' × K) × (ι → C)) //
        ∃ i, (b p.2.1.1 p.2.2).hits (xs p.2.1.2 p.2.1.1 i) p.1}
      ≃ {p : (Q → C) × ((Ω' × (ι → C)) × K) //
        ∃ i, (b p.2.1.1 p.2.1.2).hits (xs p.2.2 p.2.1.1 i) p.1} :=
    { toFun := fun p => ⟨(p.1.1, ((p.1.2.1.1, p.1.2.2), p.1.2.1.2)), p.2⟩
      invFun := fun p => ⟨(p.1.1, ((p.1.2.1.1, p.1.2.2), p.1.2.1.2)), p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine le_trans (le_of_eq (Fintype.card_congr e)) ?_
  convert h

end count

#print axioms hard_many
#print axioms HA.hits_card
#print axioms hard_seed
