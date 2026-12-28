/-
From the hd theorem's short-vector runs to the programmed game, in one inequality.

`short_le_prog` joins `link_count` and `prog_real_le_keyed`. The randomness is ω0 (the key),
N' signer seeds and the reduction's own T (the tweak seeds). The signer's coins are γ of
uniform seeds in Coin, so they may have any distribution a finite seed space gives, and m
bounds the seeds that give one commitment. The adversary depends on ω0 only.
  Pr[P on the reduction's run] ≤ Pr[P in the programmed game] + q·N'·m/|Coin|
-/
import Link

open Classical

section swap
variable {X A B D : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype D]

theorem swap_count (F : X × ((A × B) × D) → Prop) :
    Fintype.card {y : X × ((A × B) × D) // F y}
      = Fintype.card {p : X × ((A × D) × B) // F (p.1, ((p.2.1.1, p.2.2), p.2.1.2))} :=
  Fintype.card_congr
    { toFun := fun y => ⟨(y.1.1, ((y.1.2.1.1, y.1.2.2), y.1.2.1.2)), y.2⟩
      invFun := fun p => ⟨(p.1.1, ((p.1.2.1.1, p.1.2.2), p.1.2.1.2)), p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end swap

variable {R L M W Msg MsgB Rho Ch Out Ω0 T Coin : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]
  [Fintype Ω0] [Fintype T] [Fintype Coin] [Fintype M] [Fintype MsgB] [Fintype W] [Fintype Ch]

theorem short_le_prog (ch : Ch → R) (A : L →ₗ[R] M) (pr : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (t : Ω0 → M) (s : Ω0 → L) (ρ0 : Rho) (pk : Ω0 → Rho → M)
    (s' : Ω0 → Rho → L) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (ρs : Ω0 → T → ℕ → Rho) (γ : Coin → L × M) (c0 : Coin)
    (N' q m : ℕ) (a : Ω0 → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg Out)
    (P : (M × MsgB × W → Ch) → (Ω0 × (Fin N' → Coin)) × T → Out × List Rho × List (Msg × Rho) →
      Prop)
    (hm : ∀ w, (Finset.univ.filter fun c : Coin => rnd (A (γ c).1 + (γ c).2) = w).card ≤ m)
    (hs : ∀ ω, (a ω).signs N') (hq : ∀ ω, (a ω).asks q) :
    Fintype.card {y : (M × MsgB × W → Ch) × ((Ω0 × (Fin N' → Coin)) × T) //
        P y.1 y.2 (runSim (schemeSys ch A pr rt rnd enc (t y.2.1.1) (s y.2.1.1) ρ0
          (pk y.2.1.1) (s' y.2.1.1) step ok (ρs y.2.1.1 y.2.2)
          fun i => γ (str c0 N' y.2.1.2 i)) y.1 (a y.2.1.1) [] 0 [])}
        * Fintype.card ((M × MsgB) × Fin N' → Ch)
        * (Fintype.card Coin * Fintype.card (Fin N' → Coin))
      ≤ Fintype.card {p : ((M × MsgB) × (W ⊕ Fin N') → Ch) × ((Ω0 × T) × (Fin N' → Coin)) //
          P (fun x => (p.1 ∘ (progSys (fun μ => (t p.2.1.1, μ))
                (fun c : Coin => rnd (A (γ c).1 + (γ c).2))
                (fun c => baseSg ch A pr rt rnd (t p.2.1.1) (s p.2.1.1) (γ c)) N'
                (str c0 N' p.2.2)).φ N') ((x.1, x.2.1), .inl x.2.2))
            ((p.2.1.1, p.2.2), p.2.1.2)
            (runSimP (progSys (fun μ => (t p.2.1.1, μ))
                (fun c : Coin => rnd (A (γ c).1 + (γ c).2))
                (fun c => baseSg ch A pr rt rnd (t p.2.1.1) (s p.2.1.1) (γ c)) N'
                (str c0 N' p.2.2)) p.1
              ((toSA A pr rt rnd enc (t p.2.1.1) ρ0 (pk p.2.1.1) (s' p.2.1.1)
                step ok (ρs p.2.1.1 p.2.1.2) (a p.2.1.1) [] []).lift N') 0 0 []).1}
          * (Fintype.card Coin * Fintype.card (Fin N' → Coin))
        + q * m * N' * Fintype.card Coin ^ N'
          * allRuns ((M × MsgB) × (W ⊕ Fin N')) Ch ((Ω0 × T) × (Fin N' → Coin)) := by
  let F : ((M × MsgB) × (W ⊕ Fin N') → Ch) × ((Ω0 × (Fin N' → Coin)) × T) → Prop := fun y =>
    P (fun x => y.1 ((x.1, x.2.1), .inl x.2.2)) y.2
      (runRealP (progSys (fun μ => (t y.2.1.1, μ)) (fun c : Coin => rnd (A (γ c).1 + (γ c).2))
        (fun c => baseSg ch A pr rt rnd (t y.2.1.1) (s y.2.1.1) (γ c)) N'
        (str c0 N' y.2.1.2)) y.1
        ((toSA A pr rt rnd enc (t y.2.1.1) ρ0 (pk y.2.1.1) (s' y.2.1.1) step ok
          (ρs y.2.1.1 y.2.2) (a y.2.1.1) [] []).lift N') 0 0 []).1
  have h2 : Fintype.card {y // F y} = _ :=
    link_count ch A pr rt rnd enc (fun ω : (Ω0 × (Fin N' → Coin)) × T => t ω.1.1)
      (fun ω => s ω.1.1) ρ0 (fun ω => pk ω.1.1) (fun ω => s' ω.1.1) step ok
      (fun ω => ρs ω.1.1 ω.2) γ
      (fun ω => str c0 N' ω.1.2) N' (fun ω => a ω.1.1) P
  have h3 := prog_real_le_keyed (Ω' := Ω0 × T) (fun ω μ => (t ω.1, μ))
    (fun _ (c : Coin) => rnd (A (γ c).1 + (γ c).2))
    (fun ω c => baseSg ch A pr rt rnd (t ω.1) (s ω.1) (γ c)) N' q m c0
    (fun ω => toSA A pr rt rnd enc (t ω.1) ρ0 (pk ω.1) (s' ω.1) step ok (ρs ω.1 ω.2)
      (a ω.1) [] [])
    (fun G ω o => P (fun x => G ((x.1, x.2.1), .inl x.2.2)) ((ω.1.1, ω.2), ω.1.2) o.1)
    (fun _ => hm) (fun ω => toSA_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hs ω.1))
    (fun ω => toSA_asks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hq ω.1))
  have e := h2.symm.trans (swap_count F)
  refine le_trans (le_of_eq (congrArg
    (· * (Fintype.card Coin * Fintype.card (Fin N' → Coin))) e)) ?_
  convert h3

#print axioms short_le_prog
