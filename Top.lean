/-
The hd game against the hint-form programmed game, in one inequality.

`hd_le_hint` is `hd_le_prog` with `prog_le_runH` and `hintRun_real` multiplied in, for a key
t = A sk + e0:
  Pr[hd game won] ≤ Pr[short vector in hintRun at the real key]
      + ns²·mc/|Coin| + q_h·ns·mc/|Coin| + Pr[an issued tweak is large] + (q_h + 2(n+1))·m·n/|S|
The event still sends the forgery's commitment through the exchange for all ns coins.
-/
import Hop

open Polynomial Classical

theorem hop_arith (PROG HINT c CN S1 D : ℕ) (h2 : PROG * c ≤ HINT * c + D) :
    PROG * (c * CN) * S1 ≤ HINT * (c * CN) * S1 + D * CN * S1 :=
  calc PROG * (c * CN) * S1 = PROG * c * (CN * S1) := by ring
    _ ≤ (HINT * c + D) * (CN * S1) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg Rho Ch Ω0 S Coin : Type} [Fintype Rho] [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype Msg] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]

theorem hd_le_hint (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Rho → Msg) (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (pk : Ω0 → Rho → MV q (Fin k × Fin N)) (s' : Ω0 → Rho → MV q (Fin ℓ × Fin N))
    (e' : Ω0 → Rho → MV q (Fin k × Fin N))
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ)
    (a : Ω0 → Adv (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N)) Ch Rho
      ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pk ω ρ0 = t ω)
    (hm : ∀ ω v, (Finset.univ.filter fun y : S => pk ω (g y) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hkey : ∀ ω ρ, pk ω ρ = t ω + A (s' ω ρ) + e' ω ρ)
    (hfit : ∀ ω, (a ω).fits n) (hq : ∀ ω, (a ω).asks qh) (hs : ∀ ω, (a ω).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) :
    countRuns (fun p : (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × ℕ × List Msg =>
          (∃ i, i < n ∧ str ρ0 n (g ∘ p.2.2) i = o.1.2.1) ∧ o.1.1 ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk p.2.1.1 o.1.2.1) o.1.1 o.1.2.2)
          (runReal (schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pk p.2.1.1) (s' p.2.1.1) (str ρ0 n (g ∘ p.2.2))
            (fun i => γ (str c0 ns p.2.1.2 i))) p.1 (a p.2.1.1) 0 0 []))
        * (Fintype.card S * Fintype.card (Fin n → S))
        * (Fintype.card ((MV q (Fin k × Fin N) × Msg) × Fin ns → Ch)
          * (Fintype.card Coin * Fintype.card (Fin ns → Coin)))
      ≤ (Finset.univ.filter fun p : ((MV q (Fin k × Fin N) × Msg)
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
            (hintRun ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (sk p.2.1.1) (e0 p.2.1.1) γ ns w0 (str c0 ns p.2.2)
              (t p.2.1.1) p.1
              (toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t p.2.1.1) ρ0
                (pk p.2.1.1) (s' p.2.1.1) (str ρ0 n (g ∘ p.2.1.2)) (a p.2.1.1) 0 [])).1).card
          * (Fintype.card Coin * Fintype.card (Fin ns → Coin))
          * (Fintype.card S * Fintype.card (Fin n → S))
        + ns * mc * ns * Fintype.card Coin ^ ns
          * (Fintype.card ((MV q (Fin k × Fin N) × Msg)
              × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) * Fintype.card (Ω0 × (Fin n → S)))
          * Fintype.card (Fin ns → Coin) * (Fintype.card S * Fintype.card (Fin n → S))
        + qh * mc * ns * Fintype.card Coin ^ ns
          * allRuns ((MV q (Fin k × Fin N) × Msg) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)) Ch
              ((Ω0 × (Fin n → S)) × (Fin ns → Coin))
          * (Fintype.card S * Fintype.card (Fin n → S))
        + countRuns (fun p : (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → Ch)
            × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
          ∃ i : Fin n, bs < ‖s' p.2.1.1 (g (p.2.2 i))‖ ∨ be < ‖e' p.2.1.1 (g (p.2.2 i))‖)
          * (Fintype.card S * Fintype.card (Fin n → S))
          * (Fintype.card ((MV q (Fin k × Fin N) × Msg) × Fin ns → Ch)
            * (Fintype.card Coin * Fintype.card (Fin ns → Coin)))
        + (qh * m * n * Fintype.card S ^ n + 2 * ((n + 1) * m * n * Fintype.card S ^ n))
          * allRuns (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N)) Ch
              ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
          * (Fintype.card ((MV q (Fin k × Fin N) × Msg) × Fin ns → Ch)
            * (Fintype.card Coin * Fintype.card (Fin ns → Coin))) := by
  have h1 := hd_le_prog g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk pk s' e'
    γ c0 n ns qh m mc a hpk0 hm hmc hkey hfit hq hs
  have h2 := prog_le_runH (Ω' := Ω0 × (Fin n → S)) (fun ω μ => (t ω.1, μ))
    (fun _ (c : Coin) => rndV q Pw midw (A (γ c).1 + (γ c).2))
    (fun ω c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t ω.1) (sk ω.1) (γ c)) ns mc w0 c0
    (fun ω => toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ω.1) ρ0 (pk ω.1) (s' ω.1) (str ρ0 n (g ∘ ω.2)) (a ω.1) 0 [])
    (fun H ω o => shortEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
      (pairSemi (q' := q) (1 : ℝ) zero_le_one)
      (B + τ * bs + τ * be
        + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
      enc (t ω.1.1) (pk ω.1.1) (s' ω.1.1)
      (fun x => (H ∘ (progSys (fun μ => (t ω.1.1, μ))
          (fun c : Coin => rndV q Pw midw (A (γ c).1 + (γ c).2))
          (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t ω.1.1) (sk ω.1.1) (γ c)) ns (str c0 ns ω.2)).φ ns)
          ((x.1, x.2.1), .inl x.2.2)) o.1)
    (fun _ => hmc) (fun ω => toSA_fits _ _ _ _ _ _ _ _ _ _ _ ns 0 [] (hs ω.1))
  have hr : ∀ (ω : Ω0) (cs : ℕ → Coin) H
      (b : SA (MV q (Fin k × Fin N) × Msg) (MV (q / Pw) (Fin k × Fin N)) Ch
        ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
        ((Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)))
          × ℕ × List Msg)),
      (runH (fun μ => (t ω, μ)) (fun (c : Coin) (_ : Ch) => rndV q Pw midw (A (γ c).1 + (γ c).2))
          (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t ω) (sk ω) (γ c)) ns w0 cs H b 0 (fun _ => w0) []).1
        = hintRun ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (sk ω) (e0 ω) γ ns w0 cs (t ω) H b :=
    fun ω cs H b => (hintRun_real ch A _ _ _ (sk ω) (e0 ω) γ ns w0 cs (t ω) (ht ω) H b).symm
  simp only [hr] at h2
  simp only [countRuns, Fintype.card_subtype] at h1 ⊢
  refine le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (hop_arith _ _ _ _ _ _ ?_) _) _) _)
  convert h2

end final

#print axioms hd_le_hint
