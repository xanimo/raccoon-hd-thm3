/-
The chain without the forking step. Each statement here is its namesake's with the forking
term and the uniform-key term dropped: the chance the game is won is at most the chance of the
hint-form event at the real key plus the same remaining terms. That event is a SelfTargetMSIS
solution at the forgery's challenge, so adding and subtracting it at a uniform key gives a
SelfTargetMSIS term and a Hint-MLWE term with no square root.
-/
import Kdf

open Finset Classical

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

open Polynomial in
/-- `hd_le_hmlwe` before forking: the chance the game is won is at most the chance of `gameEvS`
at the real key plus the remaining terms. -/

theorem hd_le_hmlwe_st (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (s' : Ω0 → Rho → MV q (Fin ℓ × Fin N)) (e' : Ω0 → Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (a : MV q (Fin k × Fin N) → Adv (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pkU A (s' ω) (e' ω) (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A (s' ω) (e' ω) (t ω) (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (h0 : ∀ ω, ‖s' ω ρ0‖ ≤ bs ∧ ‖e' ω ρ0‖ ≤ be)
    (hfit : ∀ key, (a key).fits n) (hq : ∀ key, (a key).asks qh)
    (hs : ∀ key, (a key).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) :
    (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A (s' p.2.1.1) (e' p.2.1.1) (t p.2.1.1) o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runReal (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A (s' p.2.1.1) (e' p.2.1.1) (t p.2.1.1))
            (s' p.2.1.1) step ok
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (a (t p.2.1.1)) [] 0 [])) : ℝ)
        / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N)
          ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card :
                ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)
              → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
            × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
          ∃ ρ ∈ (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
              (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A (s' p.2.1.1) (e' p.2.1.1) (t p.2.1.1))
              (s' p.2.1.1) step ok (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1
              (a (t p.2.1.1)) [] 0 []).2.1,
            bs < ‖s' p.2.1.1 ρ‖ ∨ be < ‖e' p.2.1.1 ρ‖) : ℝ)
          / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
              ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card
            S := by
  have h := hd_le_hint_prob (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0
    t sk s' e' step ok γ c0 n ns qh m mc x0 a hpk0 hm hmc h0 hfit hq hs e0 ht w0
  have e1 : ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k ×
      Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card :
                ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)
              → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
      = ((Finset.univ.filter fun p : ((MV q (Fin k × Fin N) × MsgB)
              × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch)
            × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) =>
          gameEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (t p.2.1.1) p).card : ℝ)
          / allRuns ((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)) Ch
              ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) := by
    have ge1 := gameEv_pre ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a hs
      (fun ω : ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) => t ω.1.1) (fun ω => ω)
    convert ge1
    unfold allRuns
    exact card_inst _ _
  rw [e1]
  exact h

end final

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]


open Polynomial in
/-- `hd_final2` before forking. -/
theorem hd_final2_st (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (lvl : Rho → ℕ) (D : ℕ)
    (hbs : 0 ≤ bs) (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP (step a b) = sP a + sP b) (heP : ∀ a b, eP (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0) (he0 : eP ρ0 = 0) (hlvl : ∀ a b, lvl (step a b) = lvl a + 1)
    (hok : ∀ I par, ok I par → (par = ρ0 ∨ par ∈ I) ∧ lvl par < D)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (a : MV q (Fin k × Fin N) → Adv (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hfit : ∀ key, (a key).fits n) (hq : ∀ key, (a key).asks qh)
    (hs : ∀ key, (a key).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) :
    (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A sP eP (t p.2.1.1) o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runReal (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step ok
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (a (t p.2.1.1)) [] 0 [])) : ℝ)
        / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N)
          ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (t y.1.2.1.1)
                ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)
              → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
          / Fintype.card S
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card
            S := by
  have h := hd_le_hmlwe_st (τ := τ) g ch hch A B (D * bs) (D * be) hPt hmidt hqt hPw hmidw hqw enc
      henc ρ0 t sk (fun _ => sP) (fun _ => eP) step ok γ c0 n ns qh m mc x0 a hpk0 hm hmc (fun _ =>
      by rw [hs0, he0, norm_zero, norm_zero]; exact ⟨mul_nonneg (Nat.cast_nonneg _) hbs, mul_nonneg
      (Nat.cast_nonneg _) hbe⟩) hfit hq hs e0 ht w0
  have hT : (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
            × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
          ∃ ρ ∈ (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
              (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
              sP step ok (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1
              (a (t p.2.1.1)) [] 0 []).2.1,
            D * bs < ‖sP ρ‖ ∨ D * be < ‖eP ρ‖) : ℝ)
          / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
              ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
          / Fintype.card S := by
    have h3 := tail_union (α := MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch) (β
      := Ω0 × (Fin ns → Coin)) n
      (fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖)
    unfold countRuns allRuns
    rw [Fintype.card_subtype]
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (t := Finset.univ.filter fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) →
        Ch)
            × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
          ∃ i, bs < ‖sP (g (p.2.2 i))‖ ∨ be < ‖eP (g (p.2.2 i))‖) ?_)) (by positivity))
      (by convert h3)
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hsm
    push Not at hsm
    obtain ⟨ρ, hρ, hbig⟩ := hp
    rw [runSim_gen] at hρ
    have hinv := runGen_inv _ _ _
      (fun ρ => ‖sP ρ‖ ≤ lvl ρ * bs ∧ ‖eP ρ‖ ≤ lvl ρ * be ∧ lvl ρ ≤ D) n
      (fun I par hI ho hall => by
        obtain ⟨hpar, hl⟩ := hok I par ho
        have hc : Sys.child (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
              (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
              sP step ok (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) I par
            = step par (g (p.2.2 ⟨I.length, hI⟩)) := by
          simp [Sys.child, sysS, schemeSys, str, hI]
        have hsmall := hsm ⟨I.length, hI⟩
        have hP : ‖sP par‖ ≤ lvl par * bs ∧ ‖eP par‖ ≤ lvl par * be := by
          rcases hpar with rfl | hpar
          · rw [hs0, he0, norm_zero, norm_zero]
            exact ⟨by positivity, by positivity⟩
          · exact ⟨(hall par hpar).1, (hall par hpar).2.1⟩
        rw [hc, hsP, heP, hlvl]
        refine ⟨?_, ?_, hl⟩
        · have := norm_add_le (sP par) (sP (g (p.2.2 ⟨I.length, hI⟩)))
          push_cast
          nlinarith [hP.1, hsmall.1]
        · have := norm_add_le (eP par) (eP (g (p.2.2 ⟨I.length, hI⟩)))
          push_cast
          nlinarith [hP.2, hsmall.2])
      (a (t p.2.1.1)) [] 0 [] n (by simp) (hfit _)
      (fun ρ hρ => absurd hρ List.not_mem_nil) ρ hρ
    have hD : (lvl ρ : ℝ) ≤ D := by exact_mod_cast hinv.2.2
    rcases hbig with hb | hb
    · nlinarith [hinv.1, mul_le_mul_of_nonneg_right hD hbs]
    · nlinarith [hinv.2.1, mul_le_mul_of_nonneg_right hD hbe]
  linarith [h, hT]

end final

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin Kx ι : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]


open Polynomial in
/-- `hd_kdf` before forking. -/
theorem hd_kdf_st (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (lvl : Rho → ℕ) (D : ℕ)
    (un : Rho → Rho → Rho) (hun : ∀ a b, un a (step a b) = b) (hD : lvl ρ0 < D)
    (nk : MV q (Fin k × Fin N) → Rho → Kx)
    (hbs : 0 ≤ bs) (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP (step a b) = sP a + sP b) (heP : ∀ a b, eP (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0) (he0 : eP ρ0 = 0) (hlvl : ∀ a b, lvl (step a b) = lvl a + 1)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (aC : MV q (Fin k × Fin N) → AdvC (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch Kx ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hfit : ∀ key, (aC key).paths n) (hq : ∀ key, (aC key).asks qh)
    (hs : ∀ key, (aC key).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) :
    (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A sP eP (t p.2.1.1) o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step (okD lvl D ρ0)
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (nk (t p.2.1.1)) lvl D ρ0
            (aC (t p.2.1.1)) (fun _ => none) [] 0 [])) : ℝ)
        / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N)
          ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key =>
                flatC un (nk key) lvl D ρ0 (aC key) (fun _ => none) []) (t y.1.2.1.1) ((y.1.1,
                y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)
              → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card
            S := by
  have h := hd_final2_st (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk
      sP eP step (okD lvl D ρ0) lvl D hbs hbe hsP heP hs0 he0 hlvl (fun _ _ ho => ho) γ c0 n ns qh
      m mc x0 (fun key => flatC un (nk key) lvl D ρ0 (aC key) (fun _ => none) []) hpk0 hm hmc (fun
      key => flatC_fits _ _ _ _ _ _ _ _ _ (hfit key)) (fun key => flatC_asks _ _ _ _ _ _ _ _ _ (hq
      key)) (fun key => flatC_signs _ _ _ _ _ _ _ _ _ (hs key)) e0 ht w0
  have h0 : (Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro y _ hy
    rcases hy with hy | hy
    · exact absurd hy (not_lt.mpr (hgood y).1)
    · exact absurd hy (not_lt.mpr (hgood y).2)
  have hz : (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
      / Fintype.card S = 0 := by
    rw [h0]; simp
  simp only [runC_scheme (un := un) (hun := hun) (hD := hD)]
  linarith [h, hz]

end final

#print axioms hd_le_hmlwe_st
#print axioms hd_final2_st

#print axioms hd_kdf_st
