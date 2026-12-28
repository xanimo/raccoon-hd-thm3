/-
The event of the hint-form game, at any key, in the terms of the forking count.

`hint_acc`: for any key u ω, derived keys, commitment Wh and signer sgh, the runs of `runH`
against the reduction's adversary that end in `hintEv` are, as a fraction, at most the runs of
`bH` over q + N + 1 uniform answers that win at a query (`winsG`). `runH_fork` bounds those by
Q/|C| + √(Q·ext), ext being the chance that the extractor's output is an MSIS solution for
[A | I | −u]. At u = t = A s + e with the hint oracle of `hintRun` this is the event of
`hd_le_hint`, and at a uniform u it is the game after the Hint-MLWE step.
-/
import Top

open Finset Classical

set_option linter.unusedSectionVars false

variable {R L M W Msg MsgB Rho Ch Coin Ω : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Fintype Ω] [Fintype Ch] [Fintype M]
  [Fintype MsgB] [Fintype W] [Inhabited Ch]

omit [Fintype Ω] [Fintype Ch] [Fintype M] [Fintype MsgB] [Fintype W] [Inhabited Ch] in
theorem hintEv_iff (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (t : M)
    (pk : Rho → M) (s' : Rho → L) (N : ℕ) (H : (M × MsgB) × (W ⊕ Fin N) → Ch)
    (r : (((Msg × Rho × (R × L × W)) × List Rho × List Msg) × ℕ × List MsgB) × (ℕ → W)) :
    hintEv ch A p rt rnd up Nm Br enc t pk s' N H r ↔
      (∀ m ∈ r.1.1.2.2, ∀ ρ', enc r.1.1.1.1 (some (pk r.1.1.1.2.1)) ≠ enc m (some (pk ρ'))) ∧
        r.1.1.1.2.2.1 = ch (H (ptH N (fkT enc t pk) (fwT A p rt rnd pk) r)) ∧
        Nm (fzT A p rt rnd up t pk s' r) ≤ Br := Iff.rfl

theorem hint_acc (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (u : Ω → M) (ρ0 : Rho)
    (pk : Ω → Rho → M) (s' : Ω → Rho → L) (step : Rho → Rho → Rho)
    (ok : List Rho → Rho → Prop) (ρs : Ω → ℕ → Rho) (Wh : Ω → Coin → Ch → W)
    (sgh : Ω → Coin → Ch → R × L × W) (N : ℕ) (w0 : W) (cs : Ω → ℕ → Coin)
    (a : Ω → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (q : ℕ)
    (hq : ∀ ω, (a ω).asks q) (hs : ∀ ω, (a ω).signs N) :
    (univ.filter fun x : ((M × MsgB) × (W ⊕ Fin N) → Ch) × Ω =>
        hintEv ch A p rt rnd up Nm Br enc (u x.2) (pk x.2) (s' x.2) N x.1
          (runH (fun μ => (u x.2, μ)) (Wh x.2) (sgh x.2) N w0 (cs x.2) x.1
            (toSA A p rt rnd enc (u x.2) ρ0 (pk x.2) (s' x.2) step ok (ρs x.2) (a x.2) [] [])
            0 (fun _ => w0) [])).card
        * Fintype.card Ch ^ (q + N + 1)
      ≤ (univ.filter fun x : Ω × (Fin (q + N + 1) → Ch) => ∃ i : Fin (q + N + 1),
          winsG (fun ω oc => (ptH N (fkT enc (u ω) (pk ω)) (fwT A p rt rnd (pk ω)) oc.1,
              fwT A p rt rnd (pk ω) oc.1))
            (fun ω oc => (fwT A p rt rnd (pk ω) oc.1, fzT A p rt rnd up (u ω) (pk ω) (s' ω) oc.1))
            (bHΩ (fun ω μ => (u ω, μ)) Wh sgh N w0 cs (fun ω => fkT enc (u ω) (pk ω))
              (fun ω => fwT A p rt rnd (pk ω))
              (fun ω => toSA A p rt rnd enc (u ω) ρ0 (pk ω) (s' ω) step ok (ρs ω) (a ω) [] []))
            u ch A up Nm Br i x).card
        * Fintype.card Ch ^ Fintype.card ((M × MsgB) × (W ⊕ Fin N)) := by
  have h := runH_accF (fun (ω : Ω) (μ : MsgB) => (u ω, μ)) Wh sgh N w0 cs
    (fun ω => fkT enc (u ω) (pk ω)) (fun ω => fwT A p rt rnd (pk ω))
    (fun ω => toSA A p rt rnd enc (u ω) ρ0 (pk ω) (s' ω) step ok (ρs ω) (a ω) [] []) q
    (fun ω => toSA_asks _ _ _ _ _ _ _ _ _ _ _ _ _ q [] [] (hq ω))
    (fun ω => toSA_fits _ _ _ _ _ _ _ _ _ _ _ _ _ N [] [] (hs ω)) u ch A up Nm Br
    (fun ω => fzT A p rt rnd up (u ω) (pk ω) (s' ω)) (fun _ r => r.1.1.1.2.2.1)
    (fun ω o => fzT_sol A p rt rnd up (u ω) (pk ω) (s' ω) o)
    (fun ω r => ∀ m ∈ r.1.1.2.2, ∀ ρ',
      enc r.1.1.1.1 (some (pk ω r.1.1.1.2.1)) ≠ enc m (some (pk ω ρ')))
    (fun x hf mb hmb heq => by
      obtain ⟨m', hm', ρ', e⟩ := toSA_base A p rt rnd enc (u x.2) ρ0 (pk x.2) (s' x.2) step ok
        (ρs x.2) (fun μ => (u x.2, μ)) (Wh x.2) (sgh x.2) N w0 (cs x.2) x.1 (a x.2) [] [] 0
        (fun _ => w0) [] (fun _ h => absurd h (List.not_mem_nil)) mb hmb
      exact hf m' hm' ρ' ((Prod.mk.inj heq).2.symm.trans e))
  simp only [runΩ, ← hintEv_iff] at h
  convert h

#print axioms hint_acc
