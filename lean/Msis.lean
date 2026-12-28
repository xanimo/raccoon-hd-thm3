/-
From the reduction's short vector to MSIS.

`rverify_iff_stmsis`: what `raccoon_reduction_weak` leaves the reduction holding is a solution of
SelfTargetMSIS for [A | I | −t]: (z, u, c) with A·z + u − c·t = up w, c = H(t, μ, w) and
(z, u) short.
`fork_msis`: two such solutions with one commitment and different challenges give a nonzero
(z, u, c) with A·z + u − c·t = 0 and (z, u) within the sum of the two bounds, which is an MSIS
solution for [A | I | −t].
`fork_one`, `fork_family`: the forking lemma, counted. With the run split at a hash query into
what came before (P), the answer (C) and what came after (S), runs that accept twice from one
prefix with different answers number at least a²/|P| − a·|S|. Over the q places the fork can
be, this is  frk ≥ acc·(acc/q − 1/|C|).
-/
import Thm3

open Finset

section stmsis
variable {R L M W Msg : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M]

/-- A SelfTargetMSIS solution for [A | I | −t] with target scaled by `up`. -/
def stmsis (H : M × Msg × W → R) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (t : M) (μ : Msg) (c : R) (z : L) (u : M) (w : W) : Prop :=
  c = H (t, μ, w) ∧ A z + u - c • t = up w ∧ Nm (z, u) ≤ B

theorem rverify_iff_stmsis (H : M × Msg × W → R) (A : L →ₗ[R] M) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (t : M) (μ : Msg) (σ : R × L × W) :
    rverify H A up Nm B t μ σ
      ↔ stmsis H A up Nm B t μ σ.1 σ.2.1 (up σ.2.2 - (A σ.2.1 - σ.1 • t)) σ.2.2 := by
  unfold rverify stmsis
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by abel, h2⟩
  · rintro ⟨h1, _, h2⟩
    exact ⟨h1, h2⟩

/-- Two solutions with one commitment and different challenges give an MSIS solution:
A·z + u − c·t = 0 with c ≠ 0 and (z, u) within B₁ + B₂. -/
theorem fork_msis (H H' : M × Msg × W → R) (A : L →ₗ[R] M) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (B₁ B₂ : ℝ) (t : M) (μ μ' : Msg) (c c' : R) (z z' : L)
    (u u' : M) (w : W) (h : stmsis H A up Nm B₁ t μ c z u w)
    (h' : stmsis H' A up Nm B₂ t μ' c' z' u' w) (hc : c ≠ c') :
    A (z - z') + (u - u') - (c - c') • t = 0 ∧ c - c' ≠ 0 ∧ Nm (z - z', u - u') ≤ B₁ + B₂ := by
  obtain ⟨_, he, hn⟩ := h
  obtain ⟨_, he', hn'⟩ := h'
  refine ⟨?_, sub_ne_zero.mpr hc, ?_⟩
  · have : A (z - z') + (u - u') - (c - c') • t = (A z + u - c • t) - (A z' + u' - c' • t) := by
      rw [map_sub, sub_smul]; abel
    rw [this, he, he', sub_self]
  · have e : ((z - z', u - u') : L × M) = (z, u) - (z', u') := rfl
    rw [e]
    calc Nm ((z, u) - (z', u')) ≤ Nm (z, u) + Nm (z', u') := map_sub_le_add Nm _ _
      _ ≤ B₁ + B₂ := add_le_add hn hn'

end stmsis

section forking
variable {P C S : Type} [Fintype P] [Fintype C] [Fintype S] [DecidableEq C] [DecidableEq S]

/-- Accepting pairs from one prefix with different answers. -/
def forks (A : Finset (C × S)) : Finset ((C × S) × (C × S)) :=
  (A ×ˢ A).filter fun y => y.1.1 ≠ y.2.1

theorem forks_ge (A : Finset (C × S)) :
    A.card ^ 2 ≤ (forks A).card + A.card * Fintype.card S := by
  have hsplit : (A ×ˢ A).card
      = (forks A).card + ((A ×ˢ A).filter fun y => ¬ y.1.1 ≠ y.2.1).card :=
    (card_filter_add_card_filter_not _).symm
  have hsame : ((A ×ˢ A).filter fun y => ¬ y.1.1 ≠ y.2.1).card ≤ (A ×ˢ (univ : Finset S)).card := by
    refine card_le_card_of_injOn (fun y => (y.1, y.2.2)) ?_ ?_
    · intro y hy
      have := (mem_product.mp (mem_filter.mp hy).1).1
      simp [this]
    · intro y hy y' hy' e
      have h1 : y.1.1 = y.2.1 := not_not.mp (mem_filter.mp hy).2
      have h1' : y'.1.1 = y'.2.1 := not_not.mp (mem_filter.mp hy').2
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      refine Prod.ext e1 (Prod.ext ?_ e2)
      rw [← h1, ← h1', e1]
  rw [card_product, card_univ] at hsame
  rw [card_product] at hsplit
  have : A.card ^ 2 = A.card * A.card := sq _
  omega

/-- The forking lemma for one place, counted: with a = Σ_p |A p| accepting runs,
a² ≤ |P| · (forks + a·|S|). -/
theorem fork_one (A : P → Finset (C × S)) :
    (∑ p, (A p).card) ^ 2
      ≤ Fintype.card P * (∑ p, (forks (A p)).card + (∑ p, (A p).card) * Fintype.card S) := by
  calc (∑ p, (A p).card) ^ 2 ≤ Fintype.card P * ∑ p, (A p).card ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset P)) (f := fun p => (A p).card)
    _ ≤ Fintype.card P * ∑ p, ((forks (A p)).card + (A p).card * Fintype.card S) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun p _ => forks_ge (A p))
    _ = _ := by rw [sum_add_distrib, sum_mul]

/-- Over the places the fork can be: with a i accepting runs that fork at place i,
(Σ a i)² ≤ (number of places) · Σ |P i| · (forks i + a i · |S i|). -/
theorem fork_family {ι : Type} [Fintype ι] (Pi Si : ι → Type) [∀ i, Fintype (Pi i)]
    [∀ i, Fintype (Si i)] [∀ i, DecidableEq (Si i)] (A : ∀ i, Pi i → Finset (C × Si i)) :
    (∑ i, ∑ p, (A i p).card) ^ 2
      ≤ Fintype.card ι * ∑ i, Fintype.card (Pi i)
        * (∑ p, (forks (A i p)).card + (∑ p, (A i p).card) * Fintype.card (Si i)) := by
  calc (∑ i, ∑ p, (A i p).card) ^ 2 ≤ Fintype.card ι * ∑ i, (∑ p, (A i p).card) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι))
          (f := fun i => ∑ p, (A i p).card)
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum fun i _ => fork_one (A i))

end forking

#print axioms rverify_iff_stmsis
#print axioms fork_msis
#print axioms fork_family
