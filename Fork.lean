/-
The forking lemma for an algorithm that only asks the hash, and what a fork gives.

`HA` is such an algorithm as a tree. Its oracle is a list of q answers, the i-th query getting
the i-th answer. `HA.query_prefix`: the n-th query depends only on the answers before it.
`fork_split`: for a set A of runs, a map f to what is kept and a map c to what is redrawn,
|A|² ≤ |P|·(pairs of A with f equal and c different + |A|).
`fork_index`: with acc i the runs that win at query i, and the i-th answer redrawn,
  (Σ acc i)²·|C| ≤ q·(all runs)·(forking pairs + Σ acc i),
which is  frk ≥ acc·(acc/q − 1/|C|).
`fork_pair_msis`: a forking pair at i asked the same i-th query, so the two outputs share
the commitment and differ in the challenge, and `fork_msis` gives A·z + u − c·t = 0 with c ≠ 0
and (z, u) within 2B.
-/
import Msis

open Finset

section count
variable {X P C : Type} [Fintype P] [DecidableEq X] [DecidableEq P] [DecidableEq C]

/-- Pairs of A that agree on what is kept and differ on what is redrawn. -/
def forkPairs (f : X → P) (c : X → C) (A : Finset X) : Finset (X × X) :=
  (A ×ˢ A).filter fun y => f y.1 = f y.2 ∧ c y.1 ≠ c y.2

/-- The runs of A over one kept part. -/
def fib (f : X → P) (A : Finset X) (p : P) : Finset X := A.filter fun x => f x = p

omit [Fintype P] [DecidableEq X] [DecidableEq C] in
theorem mem_fib (f : X → P) (A : Finset X) (p : P) (x : X) : x ∈ fib f A p ↔ x ∈ A ∧ f x = p := by
  unfold fib; exact mem_filter

theorem fork_split (f : X → P) (c : X → C) (hinj : ∀ x x', f x = f x' → c x = c x' → x = x')
    (A : Finset X) :
    A.card ^ 2 ≤ Fintype.card P * ((forkPairs f c A).card + A.card) := by
  have hA : A.card = ∑ p, (fib f A p).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hF : (forkPairs f c A).card
      = ∑ p, ((forkPairs f c A).filter fun y => f y.1 = p).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hp : ∀ p, (fib f A p).card ^ 2
      ≤ ((forkPairs f c A).filter fun y => f y.1 = p).card + (fib f A p).card := by
    intro p
    have hsplit := card_filter_add_card_filter_not (s := fib f A p ×ˢ fib f A p)
      (fun y => c y.1 ≠ c y.2)
    have h1 : ((fib f A p ×ˢ fib f A p).filter fun y => c y.1 ≠ c y.2).card
        ≤ ((forkPairs f c A).filter fun y => f y.1 = p).card := by
      refine card_le_card fun y hy => ?_
      obtain ⟨hm, hne⟩ := mem_filter.mp hy
      obtain ⟨m1, m2⟩ := mem_product.mp hm
      obtain ⟨a1, f1⟩ := (mem_fib f A p _).mp m1
      obtain ⟨a2, f2⟩ := (mem_fib f A p _).mp m2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a1, a2⟩, f1.trans f2.symm, hne⟩, f1⟩
    have key : ∀ y ∈ ((fib f A p ×ˢ fib f A p).filter fun y => ¬ c y.1 ≠ c y.2), y.2 = y.1 := by
      intro y hy
      obtain ⟨hm, hc⟩ := mem_filter.mp hy
      obtain ⟨m1, m2⟩ := mem_product.mp hm
      exact hinj _ _ (((mem_fib f A p _).mp m2).2.trans ((mem_fib f A p _).mp m1).2.symm)
        (not_not.mp hc).symm
    have h2 : ((fib f A p ×ˢ fib f A p).filter fun y => ¬ c y.1 ≠ c y.2).card
        ≤ (fib f A p).card := by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro y hy
        exact (mem_product.mp (mem_filter.mp hy).1).1
      · intro y hy y' hy' e
        exact Prod.ext e (by rw [key y hy, key y' hy', e])
    rw [card_product] at hsplit
    have : (fib f A p).card ^ 2 = (fib f A p).card * (fib f A p).card := sq _
    omega
  calc A.card ^ 2 = (∑ p, (fib f A p).card) ^ 2 := by rw [← hA]
    _ ≤ Fintype.card P * ∑ p, (fib f A p).card ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset P))
          (f := fun p => (fib f A p).card)
    _ ≤ Fintype.card P * ∑ p, (((forkPairs f c A).filter fun y => f y.1 = p).card
          + (fib f A p).card) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun p _ => hp p)
    _ = _ := by rw [sum_add_distrib, ← hF, ← hA]

end count

section index
variable {Ω C : Type} [Fintype Ω] [Fintype C] [DecidableEq Ω] [DecidableEq C] {q : ℕ}

/-- A run without its i-th answer. -/
def offAt (i : Fin q) (x : Ω × (Fin q → C)) : Ω × ({j : Fin q // j ≠ i} → C) :=
  (x.1, fun j => x.2 j)

omit [Fintype Ω] [Fintype C] [DecidableEq Ω] [DecidableEq C] in
theorem offAt_inj (i : Fin q) (x x' : Ω × (Fin q → C)) (h1 : offAt i x = offAt i x')
    (h2 : x.2 i = x'.2 i) : x = x' := by
  obtain ⟨ω, h⟩ := x
  obtain ⟨ω', h'⟩ := x'
  simp only [offAt, Prod.mk.injEq] at h1
  obtain ⟨e1, e2⟩ := h1
  refine Prod.ext e1 (funext fun j => ?_)
  by_cases hj : j = i
  · rw [hj]; exact h2
  · exact congrFun e2 ⟨j, hj⟩

theorem card_offAt (i : Fin q) :
    Fintype.card (Ω × ({j : Fin q // j ≠ i} → C)) * Fintype.card C
      = Fintype.card (Ω × (Fin q → C)) := by
  have := Fintype.card_congr (Equiv.funSplitAt i C)
  rw [Fintype.card_prod] at this
  rw [Fintype.card_prod, Fintype.card_prod, this]
  ring

/-- The forking lemma over the q places, with the i-th answer redrawn. -/
theorem fork_index (acc : Fin q → Finset (Ω × (Fin q → C))) :
    (∑ i, (acc i).card) ^ 2 * Fintype.card C
      ≤ q * (Fintype.card (Ω × (Fin q → C))
        * ∑ i, ((forkPairs (offAt i) (fun x => x.2 i) (acc i)).card + (acc i).card)) := by
  have h1 : ∀ i, (acc i).card ^ 2 * Fintype.card C
      ≤ Fintype.card (Ω × (Fin q → C))
        * ((forkPairs (offAt i) (fun x => x.2 i) (acc i)).card + (acc i).card) := by
    intro i
    have := fork_split (offAt i) (fun x : Ω × (Fin q → C) => x.2 i) (offAt_inj i) (acc i)
    calc _ ≤ Fintype.card (Ω × ({j : Fin q // j ≠ i} → C))
          * ((forkPairs (offAt i) (fun x => x.2 i) (acc i)).card + (acc i).card)
          * Fintype.card C := Nat.mul_le_mul_right _ this
      _ = _ := by rw [← card_offAt i]; ring
  have h2 : (∑ i, (acc i).card) ^ 2 ≤ q * ∑ i, (acc i).card ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin q)))
      (f := fun i => (acc i).card)
  calc _ ≤ q * (∑ i, (acc i).card ^ 2) * Fintype.card C := Nat.mul_le_mul_right _ h2
    _ = q * ∑ i, (acc i).card ^ 2 * Fintype.card C := by rw [mul_assoc, sum_mul]
    _ ≤ q * ∑ i, Fintype.card (Ω × (Fin q → C))
          * ((forkPairs (offAt i) (fun x => x.2 i) (acc i)).card + (acc i).card) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun i _ => h1 i)
    _ = _ := by simp only [mul_sum]

end index

/-- An algorithm that asks the hash and stops with an output. -/
inductive HA (Q C Out : Type) : Type
  | done : Out → HA Q C Out
  | ask : Q → (C → HA Q C Out) → HA Q C Out

variable {Q C Out : Type}

/-- The output when the n-th query is answered h n. -/
def HA.out : HA Q C Out → (ℕ → C) → Out
  | .done o, _ => o
  | .ask _ k, h => (k (h 0)).out fun n => h (n + 1)

/-- The n-th query. -/
def HA.query : HA Q C Out → (ℕ → C) → ℕ → Option Q
  | .done _, _, _ => none
  | .ask x _, _, 0 => some x
  | .ask _ k, h, n + 1 => (k (h 0)).query (fun m => h (m + 1)) n

theorem HA.query_prefix (a : HA Q C Out) (h h' : ℕ → C) (n : ℕ) (hp : ∀ m < n, h m = h' m) :
    a.query h n = a.query h' n := by
  induction a generalizing h h' n with
  | done o => simp [HA.query]
  | ask x k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [HA.query]
      rw [hp 0 (Nat.succ_pos n)]
      exact ih _ _ _ n fun m hm => hp (m + 1) (Nat.succ_lt_succ hm)

/-- q answers as a stream. -/
def strm [Inhabited C] {q : ℕ} (h : Fin q → C) (n : ℕ) : C := if hn : n < q then h ⟨n, hn⟩ else default

section msis
variable {R L M W Msg Ω Qx : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [Inhabited C] {q : ℕ}

/-- The run wins at query i: the i-th query was the key, the output's message and its
commitment, and the output is a short vector for the challenge that query was answered.
`e` places (key, message, commitment) among the algorithm's hash points, and may depend on ω. -/
def winsAt (e : Ω → M × Msg × W → Qx) (a : Ω → HA Qx C (Msg × W × L × M)) (t : Ω → M) (ch : C → R)
    (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (i : Fin q)
    (x : Ω × (Fin q → C)) : Prop :=
  (a x.1).query (strm x.2) i
      = some (e x.1 (t x.1, ((a x.1).out (strm x.2)).1, ((a x.1).out (strm x.2)).2.1))
    ∧ A ((a x.1).out (strm x.2)).2.2.1 + ((a x.1).out (strm x.2)).2.2.2 - ch (x.2 i) • t x.1
      = up ((a x.1).out (strm x.2)).2.1
    ∧ Nm (((a x.1).out (strm x.2)).2.2.1, ((a x.1).out (strm x.2)).2.2.2) ≤ B

/-- The difference of two runs' outputs is an MSIS solution for [A | I | −t], with the
difference of the challenges at place i. -/
def forkSol (a : Ω → HA Qx C (Msg × W × L × M)) (t : Ω → M) (ch : C → R) (A : L →ₗ[R] M)
    (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (i : Fin q) (x x' : Ω × (Fin q → C)) : Prop :=
  A (((a x.1).out (strm x.2)).2.2.1 - ((a x'.1).out (strm x'.2)).2.2.1)
      + (((a x.1).out (strm x.2)).2.2.2 - ((a x'.1).out (strm x'.2)).2.2.2)
      - (ch (x.2 i) - ch (x'.2 i)) • t x.1 = 0
    ∧ ch (x.2 i) - ch (x'.2 i) ≠ 0
    ∧ Nm (((a x.1).out (strm x.2)).2.2.1 - ((a x'.1).out (strm x'.2)).2.2.1,
        ((a x.1).out (strm x.2)).2.2.2 - ((a x'.1).out (strm x'.2)).2.2.2) ≤ B + B

/-- For a forking pair that difference is a solution. -/
theorem fork_pair_msis (e : Ω → M × Msg × W → Qx)
    (hinj : ∀ ω x y, e ω x = e ω y → x.2.2 = y.2.2)
    (a : Ω → HA Qx C (Msg × W × L × M)) (t : Ω → M) (ch : C → R)
    (hch : Function.Injective ch) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (i : Fin q) (x x' : Ω × (Fin q → C)) (hw : winsAt e a t ch A up Nm B i x)
    (hw' : winsAt e a t ch A up Nm B i x') (hoff : offAt i x = offAt i x') (hne : x.2 i ≠ x'.2 i) :
    forkSol a t ch A Nm B i x x' := by
  unfold forkSol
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
  have hwEq : ((a ω).out (strm h')).2.1 = ((a ω).out (strm h)).2.1 := by
    exact hinj _ _ _ (Option.some.inj hq)
  rw [hwEq] at he'
  obtain ⟨h1, h2, h3⟩ := fork_msis (fun _ => ch (h i)) (fun _ => ch (h' i)) A up Nm B B (t ω)
    ((a ω).out (strm h)).1 ((a ω).out (strm h')).1 (ch (h i)) (ch (h' i))
    ((a ω).out (strm h)).2.2.1 ((a ω).out (strm h')).2.2.1
    ((a ω).out (strm h)).2.2.2 ((a ω).out (strm h')).2.2.2 ((a ω).out (strm h)).2.1
    ⟨rfl, he, hn⟩ ⟨rfl, he', hn'⟩ (fun e => hne (hch e))
  exact ⟨h1, h2, h3⟩

end msis

#print axioms fork_split
#print axioms fork_index
#print axioms HA.query_prefix
#print axioms fork_pair_msis
