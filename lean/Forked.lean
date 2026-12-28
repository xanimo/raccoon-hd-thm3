/-
The forking count down to MSIS.

`fork_count` joins `fork_index` and `fork_pair_msis`. For a hash-only algorithm that asks no
point twice, a run wins at no more than one query (`HA.query_inj`), so the places add up. The
extractor runs the algorithm, finds the query it won at, redraws that answer, runs again and
subtracts the two outputs. `e` places (key, message, commitment) among the algorithm's hash
points and may depend on ω. With acc the fraction of winning runs over the key part and q
uniform answers, and ext the fraction of (run, redrawn answer) for which the extractor's
output is an MSIS solution of norm 2B for [A | I | −t] (`forkSol`):
  acc² ≤ q·(ext + acc/|C|)
-/
import Lazy

open Finset Classical

variable {Q C Out : Type}

theorem HA.avoids_query (a : HA Q C Out) (x : Q) (ha : a.avoids x) (h : ℕ → C) (n : ℕ) :
    a.query h n ≠ some x := by
  induction a generalizing h n with
  | done o => simp [HA.query]
  | ask y k ih =>
    cases n with
    | zero =>
      simp only [HA.query]
      intro e
      exact ha.1 (Option.some.inj e)
    | succ n =>
      simp only [HA.query]
      exact ih _ (ha.2 _) _ n

/-- An algorithm that asks no point twice asks a given point at one place at most. -/
theorem HA.query_inj (a : HA Q C Out) (hn : a.noRep) (h : ℕ → C) (i j : ℕ) (x : Q)
    (hi : a.query h i = some x) (hj : a.query h j = some x) : i = j := by
  induction a generalizing h i j with
  | done o => simp [HA.query] at hi
  | ask y k ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [HA.query] at hi hj
        rw [← Option.some.inj hi] at hj
        exact absurd hj (HA.avoids_query _ y (hn _).1 _ j)
    | succ i =>
      cases j with
      | zero =>
        simp only [HA.query] at hi hj
        rw [← Option.some.inj hj] at hi
        exact absurd hi (HA.avoids_query _ y (hn _).1 _ i)
      | succ j =>
        simp only [HA.query] at hi hj
        rw [ih _ (hn _).2 _ i j hi hj]

section count
variable {R L M W Msg Ω : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [Inhabited C] [Fintype Ω] [Fintype C] [DecidableEq Ω]
  [DecidableEq C] {q : ℕ}

omit [Fintype Ω] [Fintype C] [DecidableEq Ω] [Inhabited C] in
theorem upd_eq (i : Fin q) (x x' : Ω × (Fin q → C)) (hoff : offAt i x = offAt i x') :
    (x.1, Function.update x.2 i (x'.2 i)) = x' := by
  refine offAt_inj i _ _ (Eq.trans ?_ hoff) (Function.update_self _ _ _)
  unfold offAt
  exact Prod.ext rfl (funext fun j => Function.update_of_ne j.2 _ _)

/-- The forking lemma for the extractor that runs the algorithm, finds the query it won at,
redraws that answer, runs again and subtracts. Its successes are counted over a run and one
redrawn answer. -/
theorem fork_count {Qx : Type} (e : Ω → M × Msg × W → Qx)
    (he : ∀ ω x y, e ω x = e ω y → x.2.2 = y.2.2)
    (a : Ω → HA Qx C (Msg × W × L × M)) (t : Ω → M) (ch : C → R)
    (hch : Function.Injective ch) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (hrep : ∀ ω, (a ω).noRep) :
    (univ.filter fun x : Ω × (Fin q → C) => ∃ i : Fin q, winsAt e a t ch A up Nm B i x).card ^ 2
        * Fintype.card C
      ≤ q * (Fintype.card (Ω × (Fin q → C))
        * ((univ.filter fun y : (Ω × (Fin q → C)) × C => ∃ i : Fin q,
              winsAt e a t ch A up Nm B i y.1 ∧
              forkSol a t ch A Nm B i y.1 (y.1.1, Function.update y.1.2 i y.2)).card
          + (univ.filter fun x : Ω × (Fin q → C) =>
              ∃ i : Fin q, winsAt e a t ch A up Nm B i x).card)) := by
  let acc : Fin q → Finset (Ω × (Fin q → C)) := fun i =>
    univ.filter fun x => winsAt e a t ch A up Nm B i x
  have hone : ∀ x i j, x ∈ acc i → x ∈ acc j → i = j := by
    intro x i j hi hj
    have h1 := (mem_filter.mp hi).2.1
    have h2 := (mem_filter.mp hj).2.1
    exact Fin.ext (HA.query_inj _ (hrep x.1) _ _ _ _ h1 h2)
  have hW : ∑ i, (acc i).card
      = (univ.filter fun x : Ω × (Fin q → C) =>
          ∃ i : Fin q, winsAt e a t ch A up Nm B i x).card := by
    rw [← card_biUnion]
    · congr 1
      ext x
      simp [acc]
    · intro i _ j _ hij
      exact disjoint_left.mpr fun x hi hj => hij (hone x i j hi hj)
  have hfp : ∑ i, (forkPairs (offAt i) (fun x : Ω × (Fin q → C) => x.2 i) (acc i)).card
      ≤ (univ.filter fun y : (Ω × (Fin q → C)) × C => ∃ i : Fin q,
          winsAt e a t ch A up Nm B i y.1 ∧
          forkSol a t ch A Nm B i y.1 (y.1.1, Function.update y.1.2 i y.2)).card := by
    have e1 : ∑ i, (forkPairs (offAt i) (fun x : Ω × (Fin q → C) => x.2 i) (acc i)).card
        = ((univ : Finset (Fin q)).sigma fun i =>
            forkPairs (offAt i) (fun x : Ω × (Fin q → C) => x.2 i) (acc i)).card :=
      (card_sigma _ _).symm
    rw [e1]
    refine card_le_card_of_injOn (fun s => (s.2.1, s.2.2.2 s.1)) ?_ ?_
    · rintro ⟨i, x, x'⟩ hs
      have hm := (mem_sigma.mp hs).2
      obtain ⟨hp, hoff, hne⟩ := mem_filter.mp hm
      have hx := (mem_filter.mp (mem_product.mp hp).1).2
      have hx' := (mem_filter.mp (mem_product.mp hp).2).2
      simp only at hoff hne hx hx'
      refine mem_filter.mpr ⟨mem_univ _, i, hx, ?_⟩
      show forkSol a t ch A Nm B i x (x.1, Function.update x.2 i (x'.2 i))
      rw [upd_eq i x x' hoff]
      exact fork_pair_msis e he a t ch hch A up Nm B i x x' hx hx' hoff hne
    · rintro ⟨i, x, x'⟩ hs ⟨j, y, y'⟩ hs' e
      have hm := (mem_sigma.mp (mem_coe.mp hs)).2
      have hm' := (mem_sigma.mp (mem_coe.mp hs')).2
      obtain ⟨hp, hoff, _⟩ := mem_filter.mp hm
      obtain ⟨hp', hoff', _⟩ := mem_filter.mp hm'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      simp only at hp hp' hoff hoff' e1 e2
      subst e1
      have hij : i = j := hone x i j (mem_product.mp hp).1 (mem_product.mp hp').1
      subst hij
      have : x' = y' := offAt_inj i x' y' (hoff.symm.trans hoff') e2
      subst this
      rfl
  have h := fork_index acc
  calc _ = (∑ i, (acc i).card) ^ 2 * Fintype.card C := by rw [hW]
    _ ≤ q * (Fintype.card (Ω × (Fin q → C))
        * ∑ i, ((forkPairs (offAt i) (fun x : Ω × (Fin q → C) => x.2 i) (acc i)).card
          + (acc i).card)) := h
    _ = q * (Fintype.card (Ω × (Fin q → C))
        * (∑ i, (forkPairs (offAt i) (fun x : Ω × (Fin q → C) => x.2 i) (acc i)).card
          + (univ.filter fun x : Ω × (Fin q → C) =>
              ∃ i : Fin q, winsAt e a t ch A up Nm B i x).card)) := by rw [sum_add_distrib, hW]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hfp _))

end count

#print axioms HA.query_inj
#print axioms fork_count
