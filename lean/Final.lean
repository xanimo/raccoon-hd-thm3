/-
The hd game against the programmed base game, in one inequality.

`hd_le_prog` is `raccoon_reduction_keyed` and `short_le_prog` multiplied out. The randomness
is ω0 (the key), ns signer seeds, n tweak seeds and the oracle. The adversary is given ω0.
  Pr[hd game won] ≤ Pr[short vector in the programmed base game]
      + q_h·ns·mc/|Coin| + Pr[a handle the reduction issued is large]
      + 3·(q_h + n + 1)·m·n/|S|
-/
import Chain

open Polynomial Classical

theorem chain_arith (RW X SV SV' BIG D E Y PROG D2 : ℕ) (e : SV = SV')
    (h1 : RW * X ≤ SV * X + BIG * X + D) (h2 : SV' * E * Y ≤ PROG * Y + D2) :
    RW * X * (E * Y) ≤ PROG * Y * X + D2 * X + BIG * X * (E * Y) + D * (E * Y) := by
  subst e
  nlinarith [Nat.mul_le_mul_right (E * Y) h1, Nat.mul_le_mul_right X h2]

theorem countRuns_eq {Q C Ω : Type} [Fintype Q] [Fintype C] [Fintype Ω]
    (P : (Q → C) × Ω → Prop) {inst : Fintype {p : (Q → C) × Ω // P p}} :
    @Fintype.card {p : (Q → C) × Ω // P p} inst = countRuns P := by
  unfold countRuns
  congr 1
  exact Subsingleton.elim _ _

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]

theorem hd_le_prog (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (pk : Ω0 → Rho → MV q (Fin k × Fin N)) (s' : Ω0 → Rho → MV q (Fin ℓ × Fin N))
    (e' : Ω0 → Rho → MV q (Fin k × Fin N)) (step : Rho → Rho → Rho)
    (ok : List Rho → Rho → Prop)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (a : Ω0 → Adv (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch Rho
      ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pk ω ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S => pk ω (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hkey : ∀ ω ρ, pk ω ρ = t ω + A (s' ω ρ) + e' ω ρ)
    (h0 : ∀ ω, ‖s' ω ρ0‖ ≤ bs ∧ ‖e' ω ρ0‖ ≤ be)
    (hfit : ∀ ω, (a ω).fits n) (hq : ∀ ω, (a ω).asks qh) (hs : ∀ ω, (a ω).signs ns) :
    countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk p.2.1.1 o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runReal (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pk p.2.1.1) (s' p.2.1.1) step ok
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (a p.2.1.1) [] 0 []))
        * (Fintype.card S * Fintype.card (Fin n → S))
        * (Fintype.card ((MV q (Fin k × Fin N) × MsgB) × Fin ns → Ch)
          * (Fintype.card Coin * Fintype.card (Fin ns → Coin)))
      ≤ countRuns (fun p : ((MV q (Fin k × Fin N) × MsgB)
              × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch)
            × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) =>
          shortEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc (t p.2.1.1) (pk p.2.1.1) (s' p.2.1.1)
            (fun x => (p.1 ∘ (progSys (fun μ => (t p.2.1.1, μ))
                (fun c : Coin => rndV q Pw midw (A (γ c).1 + (γ c).2))
                (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
                  (t p.2.1.1) (sk p.2.1.1) (γ c)) ns (str c0 ns p.2.2)).φ ns)
                ((x.1, x.2.1), .inl x.2.2))
            (runSimP (progSys (fun μ => (t p.2.1.1, μ))
                (fun c : Coin => rndV q Pw midw (A (γ c).1 + (γ c).2))
                (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
                  (t p.2.1.1) (sk p.2.1.1) (γ c)) ns (str c0 ns p.2.2)) p.1
              ((toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t p.2.1.1) ρ0
                (pk p.2.1.1) (s' p.2.1.1) step ok (str ρ0 n (g ∘ p.2.1.2)) (a p.2.1.1) [] []).lift ns)
              0 0 []).1)
          * (Fintype.card Coin * Fintype.card (Fin ns → Coin))
          * (Fintype.card S * Fintype.card (Fin n → S))
        + qh * mc * ns * Fintype.card Coin ^ ns
          * allRuns ((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)) Ch
              ((Ω0 × (Fin n → S)) × (Fin ns → Coin))
          * (Fintype.card S * Fintype.card (Fin n → S))
        + countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
            × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
          ∃ ρ ∈ (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
              (t p.2.1.1) (sk p.2.1.1) ρ0 (pk p.2.1.1) (s' p.2.1.1) step ok
              (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (a p.2.1.1) [] 0 []).2.1,
            bs < ‖s' p.2.1.1 ρ‖ ∨ be < ‖e' p.2.1.1 ρ‖)
          * (Fintype.card S * Fintype.card (Fin n → S))
          * (Fintype.card ((MV q (Fin k × Fin N) × MsgB) × Fin ns → Ch)
            * (Fintype.card Coin * Fintype.card (Fin ns → Coin)))
        + ((qh + n + 1) * m * n * Fintype.card S ^ n
            + 2 * ((qh + n + 1) * m * n * Fintype.card S ^ n))
          * allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
              ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
          * (Fintype.card ((MV q (Fin k × Fin N) × MsgB) × Fin ns → Ch)
            * (Fintype.card Coin * Fintype.card (Fin ns → Coin))) := by
  have h1 := raccoon_reduction_keyed (Ω' := Ω0 × (Fin ns → Coin)) g ch hch A B bs be hPt hmidt
    hqt hPw hmidw hqw enc henc ρ0 (fun ω => t ω.1) (fun ω => sk ω.1) (fun ω => pk ω.1)
    (fun ω => s' ω.1) (fun ω => e' ω.1) step ok (fun ω i => γ (str c0 ns ω.2 i)) n qh m x0
    (fun ω => a ω.1) (fun ω => hpk0 ω.1) (fun ω => hm ω.1) (fun ω => hkey ω.1)
    (fun ω => h0 ω.1) (fun ω => hfit ω.1) (fun ω => hq ω.1)
  have h2 := short_le_prog ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc t sk ρ0
    pk s' step ok (fun (_ : Ω0) (f : Fin n → S) => str ρ0 n (g ∘ f)) γ c0 ns qh mc a
    (fun H ω o => shortEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
      (pairSemi (q' := q) (1 : ℝ) zero_le_one)
      (B + τ * bs + τ * be
        + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
      enc (t ω.1.1) (pk ω.1.1) (s' ω.1.1) H o) hmc hs hq
  simp only [countRuns_eq] at h1 h2
  exact chain_arith _ _ _ _ _ _ _ _ _ _ rfl h1 h2

end final

#print axioms hd_le_prog
