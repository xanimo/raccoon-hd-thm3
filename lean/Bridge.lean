/-
From a property of the run's end to the winning runs `fork_count` counts.

`acc_bridge`: algorithms a ω over a uniform oracle end in o, from which `sol ω o` is a
candidate (message, commitment, z, u) and `cR ω o` the challenge it was made for, with
A z + u − cR·t = up w. The runs in which cR is the oracle's challenge at the candidate's point
and (z, u) is within B are, as a fraction, at most the runs over n + 1 uniform answers that
`winsAt` some query, for the algorithm that asks the candidate's point before it stops, asks
no point twice and outputs the candidate.
-/
import Asked

open Finset Classical

variable {Q C Out Out' : Type}

/-- The same algorithm with f of its output. -/
def HA.map (f : Out → Out') : HA Q C Out → HA Q C Out'
  | .done o => .done (f o)
  | .ask x k => .ask x fun c => (k c).map f

theorem HA.map_out (f : Out → Out') (a : HA Q C Out) (h : ℕ → C) :
    (a.map f).out h = f (a.out h) := by
  induction a generalizing h with
  | done o => rfl
  | ask x k ih => simp only [HA.map, HA.out, ih]

theorem HA.map_query (f : Out → Out') (a : HA Q C Out) (h : ℕ → C) (n : ℕ) :
    (a.map f).query h n = a.query h n := by
  induction a generalizing h n with
  | done o => rfl
  | ask x k ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [HA.map, HA.query, ih]

theorem HA.map_avoids (f : Out → Out') (a : HA Q C Out) (x : Q) (ha : a.avoids x) :
    (a.map f).avoids x := by
  induction a with
  | done o => trivial
  | ask y k ih => exact ⟨ha.1, fun c => ih c (ha.2 c)⟩

theorem HA.map_noRep (f : Out → Out') (a : HA Q C Out) (ha : a.noRep) : (a.map f).noRep := by
  induction a with
  | done o => trivial
  | ask y k ih => exact fun c => ⟨HA.map_avoids f _ y (ha c).1, ih c (ha c).2⟩

theorem card_filter_snd {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ b, (univ.filter fun a => P (a, b)).card := by
  simp only [card_filter]
  exact Fintype.sum_prod_type_right _

theorem card_filter_fst {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ a, (univ.filter fun b => P (a, b)).card := by
  simp only [card_filter]
  exact Fintype.sum_prod_type _

section bridge
variable {R L M W Msg Ω Qx Oe : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [Inhabited C] [Fintype Ω] [Fintype C] [Fintype Qx]

theorem acc_bridge (a : Ω → HA Qx C Oe) (n : ℕ) (hf : ∀ ω, (a ω).fitsQ n)
    (e : Ω → M × Msg × W → Qx) (t : Ω → M) (ch : C → R) (A : L →ₗ[R] M) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (sol : Ω → Oe → Msg × W × L × M)
    (cR : Ω → Oe → R)
    (hsol : ∀ ω o, A (sol ω o).2.2.1 + (sol ω o).2.2.2 - cR ω o • t ω = up (sol ω o).2.1) :
    (univ.filter fun p : (Qx → C) × Ω =>
        cR p.2 ((a p.2).trF p.1).2
            = ch (p.1 (e p.2 (t p.2, (sol p.2 ((a p.2).trF p.1).2).1,
              (sol p.2 ((a p.2).trF p.1).2).2.1))) ∧
          Nm ((sol p.2 ((a p.2).trF p.1).2).2.2.1, (sol p.2 ((a p.2).trF p.1).2).2.2.2) ≤ B).card
        * Fintype.card C ^ (n + 1)
      ≤ (univ.filter fun x : Ω × (Fin (n + 1) → C) => ∃ i : Fin (n + 1),
          winsAt e (fun ω => (((a ω).final fun o => e ω (t ω, (sol ω o).1, (sol ω o).2.1)).memo
            fun _ => none).map fun oc => sol ω oc.1) t ch A up Nm B i x).card
        * Fintype.card C ^ Fintype.card Qx := by
  rw [card_filter_snd, card_filter_fst, sum_mul, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  have h := asked_count (a ω) (fun o => e ω (t ω, (sol ω o).1, (sol ω o).2.1)) n (hf ω)
    (fun oc => cR ω oc.1 = ch oc.2 ∧ Nm ((sol ω oc.1).2.2.1, (sol ω oc.1).2.2.2) ≤ B)
  refine le_trans (le_of_eq ?_) (le_trans h (Nat.mul_le_mul_right _ (card_le_card ?_)))
  · congr!
  · intro hh hmem
    rw [Finset.filter_congr_decidable, mem_filter] at hmem
    obtain ⟨_, ⟨hc, hnm⟩, i, hq, hans⟩ := hmem
    rw [mem_filter]
    refine ⟨mem_univ _, i, ?_, ?_, ?_⟩
    · simp only [HA.map_query, HA.map_out]
      exact hq
    · simp only [HA.map_out]
      rw [← hans, ← hc]
      exact hsol ω _
    · simp only [HA.map_out]
      exact hnm

end bridge

#print axioms acc_bridge
