/-
The forking count with a hash point that is a function of the run's output.

`winsG` is `winsAt` with the point `pt ω o` and the candidate `sol ω o` = (w, z, u) taken from
the output o. `fork_pairG` needs only that the point determines the commitment (`hinj`), and
`fork_countG` that a point is asked at one place at most (`huniq`).
  acc² ≤ q·(ext + acc/|C|),   acc ≤ q/|C| + √(q·ext)
-/
import Hint

open Finset Classical

section
variable {C R L M W Ω Qx Oe : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [Inhabited C] {q : ℕ}

def winsG (pt : Ω → Oe → Qx) (sol : Ω → Oe → W × L × M) (a : Ω → HA Qx C Oe) (t : Ω → M)
    (ch : C → R) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M)) (B : ℝ)
    (i : Fin q) (x : Ω × (Fin q → C)) : Prop :=
  (a x.1).query (strm x.2) i = some (pt x.1 ((a x.1).out (strm x.2)))
    ∧ A (sol x.1 ((a x.1).out (strm x.2))).2.1 + (sol x.1 ((a x.1).out (strm x.2))).2.2
        - ch (x.2 i) • t x.1 = up (sol x.1 ((a x.1).out (strm x.2))).1
    ∧ Nm ((sol x.1 ((a x.1).out (strm x.2))).2.1, (sol x.1 ((a x.1).out (strm x.2))).2.2) ≤ B

def forkSolG (sol : Ω → Oe → W × L × M) (a : Ω → HA Qx C Oe) (t : Ω → M) (ch : C → R)
    (A : L →ₗ[R] M) (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (i : Fin q)
    (x x' : Ω × (Fin q → C)) : Prop :=
  A ((sol x.1 ((a x.1).out (strm x.2))).2.1 - (sol x'.1 ((a x'.1).out (strm x'.2))).2.1)
      + ((sol x.1 ((a x.1).out (strm x.2))).2.2 - (sol x'.1 ((a x'.1).out (strm x'.2))).2.2)
      - (ch (x.2 i) - ch (x'.2 i)) • t x.1 = 0
    ∧ ch (x.2 i) - ch (x'.2 i) ≠ 0
    ∧ Nm ((sol x.1 ((a x.1).out (strm x.2))).2.1 - (sol x'.1 ((a x'.1).out (strm x'.2))).2.1,
        (sol x.1 ((a x.1).out (strm x.2))).2.2 - (sol x'.1 ((a x'.1).out (strm x'.2))).2.2)
      ≤ B + B

theorem fork_pairG (pt : Ω → Oe → Qx) (sol : Ω → Oe → W × L × M)
    (hinj : ∀ ω o o', pt ω o = pt ω o' → (sol ω o).1 = (sol ω o').1)
    (a : Ω → HA Qx C Oe) (t : Ω → M) (ch : C → R)
    (hch : Function.Injective ch) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (i : Fin q) (x x' : Ω × (Fin q → C)) (hw : winsG pt sol a t ch A up Nm B i x)
    (hw' : winsG pt sol a t ch A up Nm B i x') (hoff : offAt i x = offAt i x')
    (hne : x.2 i ≠ x'.2 i) : forkSolG sol a t ch A Nm B i x x' := by
  unfold forkSolG
  obtain ⟨ω, h⟩ := x
  obtain ⟨ω', h'⟩ := x'
  simp only [offAt, Prod.mk.injEq] at hoff
  obtain ⟨rfl, e2⟩ := hoff
  obtain ⟨hq, he, hn⟩ := hw
  obtain ⟨hq', he', hn'⟩ := hw'
  simp only at hq he hn hq' he' hn' hne ⊢
  have hpre : ∀ m < (i : ℕ), strm h m = strm h' m := by
    intro m hm
    have hmq : m < q := lt_trans hm i.2
    unfold strm
    rw [dif_pos hmq, dif_pos hmq]
    exact congrFun e2 ⟨⟨m, hmq⟩, fun e => by rw [← e] at hm; exact lt_irrefl _ hm⟩
  rw [HA.query_prefix (a ω) (strm h) (strm h') i hpre, hq'] at hq
  have hwEq : (sol ω ((a ω).out (strm h'))).1 = (sol ω ((a ω).out (strm h))).1 :=
    hinj _ _ _ (Option.some.inj hq)
  rw [hwEq] at he'
  exact fork_msis (Msg := Unit) (fun _ => ch (h i)) (fun _ => ch (h' i)) A up Nm B B (t ω)
    () () (ch (h i)) (ch (h' i)) _ _ _ _ _ ⟨rfl, he, hn⟩ ⟨rfl, he', hn'⟩ (fun e => hne (hch e))

variable [Fintype Ω] [Fintype C] [DecidableEq Ω] [DecidableEq C]

theorem fork_countG (pt : Ω → Oe → Qx) (sol : Ω → Oe → W × L × M)
    (hinj : ∀ ω o o', pt ω o = pt ω o' → (sol ω o).1 = (sol ω o').1)
    (a : Ω → HA Qx C Oe) (t : Ω → M) (ch : C → R)
    (hch : Function.Injective ch) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ)
    (huniq : ∀ ω (h : ℕ → C) (i j : ℕ) (y : Qx), (a ω).query h i = some y →
      (a ω).query h j = some y → i = j) :
    (univ.filter fun x : Ω × (Fin q → C) =>
        ∃ i : Fin q, winsG pt sol a t ch A up Nm B i x).card ^ 2 * Fintype.card C
      ≤ q * (Fintype.card (Ω × (Fin q → C))
        * ((univ.filter fun y : (Ω × (Fin q → C)) × C => ∃ i : Fin q,
              winsG pt sol a t ch A up Nm B i y.1 ∧
              forkSolG sol a t ch A Nm B i y.1 (y.1.1, Function.update y.1.2 i y.2)).card
          + (univ.filter fun x : Ω × (Fin q → C) =>
              ∃ i : Fin q, winsG pt sol a t ch A up Nm B i x).card)) := by
  let acc : Fin q → Finset (Ω × (Fin q → C)) := fun i =>
    univ.filter fun x => winsG pt sol a t ch A up Nm B i x
  have hone : ∀ x i j, x ∈ acc i → x ∈ acc j → i = j := by
    intro x i j hi hj
    have h1 := (mem_filter.mp hi).2.1
    have h2 := (mem_filter.mp hj).2.1
    exact Fin.ext (huniq x.1 _ _ _ _ h1 h2)
  have hW : ∑ i, (acc i).card
      = (univ.filter fun x : Ω × (Fin q → C) =>
          ∃ i : Fin q, winsG pt sol a t ch A up Nm B i x).card := by
    rw [← card_biUnion]
    · congr 1
      ext x
      simp [acc]
    · intro i _ j _ hij
      exact disjoint_left.mpr fun x hi hj => hij (hone x i j hi hj)
  have hfp : ∑ i, (forkPairs (offAt i) (fun x : Ω × (Fin q → C) => x.2 i) (acc i)).card
      ≤ (univ.filter fun y : (Ω × (Fin q → C)) × C => ∃ i : Fin q,
          winsG pt sol a t ch A up Nm B i y.1 ∧
          forkSolG sol a t ch A Nm B i y.1 (y.1.1, Function.update y.1.2 i y.2)).card := by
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
      show forkSolG sol a t ch A Nm B i x (x.1, Function.update x.2 i (x'.2 i))
      rw [upd_eq i x x' hoff]
      exact fork_pairG pt sol hinj a t ch hch A up Nm B i x x' hx hx' hoff hne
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
              ∃ i : Fin q, winsG pt sol a t ch A up Nm B i x).card)) := by
        rw [sum_add_distrib, hW]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hfp _))

theorem fork_countG_prob [Nonempty Ω] (pt : Ω → Oe → Qx) (sol : Ω → Oe → W × L × M)
    (hinj : ∀ ω o o', pt ω o = pt ω o' → (sol ω o).1 = (sol ω o').1)
    (a : Ω → HA Qx C Oe) (t : Ω → M) (ch : C → R)
    (hch : Function.Injective ch) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ)
    (huniq : ∀ ω (h : ℕ → C) (i j : ℕ) (y : Qx), (a ω).query h i = some y →
      (a ω).query h j = some y → i = j) :
    ((univ.filter fun x : Ω × (Fin q → C) =>
        ∃ i : Fin q, winsG pt sol a t ch A up Nm B i x).card : ℝ)
        / Fintype.card (Ω × (Fin q → C))
      ≤ q / Fintype.card C
        + Real.sqrt (q * (((univ.filter fun y : (Ω × (Fin q → C)) × C => ∃ i : Fin q,
            winsG pt sol a t ch A up Nm B i y.1 ∧
            forkSolG sol a t ch A Nm B i y.1 (y.1.1, Function.update y.1.2 i y.2)).card : ℝ)
          / (Fintype.card (Ω × (Fin q → C)) * Fintype.card C))) :=
  fork_prob _ _ _ _ _ Fintype.card_pos Fintype.card_pos
    (fork_countG pt sol hinj a t ch hch A up Nm B huniq)

end

#print axioms fork_countG_prob
