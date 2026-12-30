/-
The chain without the forking step. Each statement here is its namesake's with the forking
term and the uniform-key term dropped: the chance the game is won is at most the chance of the
hint-form event at the real key plus the same remaining terms. That event is a SelfTargetMSIS
solution at the forgery's challenge (`hintEv_st`), so adding and subtracting it at a uniform
key gives a SelfTargetMSIS term and a Hint-MLWE term with no square root.
-/
import Joint

open Finset Classical

section st
variable {R L M W Msg MsgB Rho Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The hint-form event gives a SelfTargetMSIS solution for [A | I | −t]: (z, u) within the
bound with A·z + u − c·t = up w, where c is the oracle's answer at the key t, the forgery's
base message and w, and w is moved to a dummy point when the run's table says so. -/
theorem hintEv_st (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (t : M) (pk : Rho → M)
    (s' : Rho → L) (N : ℕ) (H : (M × MsgB) × (W ⊕ Fin N) → Ch)
    (r : (((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB) × (ℕ → W))
    (h : hintEv ch A p rt rnd up Nm Br enc t pk s' N H r) :
    ∃ (z : L) (u : M),
      A z + u - ch (H (fkT enc t pk r, swp r.2 N r.1.2.1 (.inl (fwT A p rt rnd pk r)))) • t
        = up (fwT A p rt rnd pk r) ∧ Nm (z, u) ≤ Br := by
  obtain ⟨_, hc, hn⟩ := h
  refine ⟨_, _, ?_, hn⟩
  rw [← show r.1.1.1.2.2.1 = ch (H (fkT enc t pk r, swp r.2 N r.1.2.1 (.inl (fwT A p rt rnd pk
    r)))) from hc]
  simp only [fwT]
  abel

end st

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

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S ι α Ω₁ : Type} [Fintype S] [Fintype Ω0] [Fintype Ω₁]
  [Fintype MsgB] [Fintype Ch] [DecidableEq Ω₁] [DecidableEq α]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S] [Nonempty Ω₁] {P : ℕ}


open Polynomial in
/-- `rhs_draw` before forking: the event at the real key over the sampler's draws is within
2^-74 of its ideal weight. -/
theorem rhs_draw_st (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N))
    (f : Ω₁ → α) (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (γ' : (Fin P → α) → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N))
    (hkP : P ≤ 1152 * 2 ^ 20) (μ : ℝ) (hμ0 : 0 ≤ μ)
    (hμ : ∀ w, ∑ g ∈ (Fintype.piFinset fun _ : Fin P => T).filter
        (fun g => rndV q Pw midw (A (γ' g).1 + (γ' g).2) = w), ∏ j, Q (g j) ≤ μ)
    (B bs be : ℝ) (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB) (ρ0 : Rho)
    (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (lvl : Rho → ℕ) (D : ℕ) (c0 : Fin P → Ω₁)
    (n ns qh m : ℕ) (hk : ns * P ≤ 1152 * 2 ^ 20)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (w0 : MV (q / Pw) (Fin k × Fin N))
    (adv : MV q (Fin k × Fin N) → Adv (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (X : ℝ)
    (h : X ≤ ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) ×
        MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → (Fin
        P → Ω₁)))) × (Fin ns → Ch) => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw
        midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be)
        + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step
        (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) (γ' ∘ fun (c : Fin P → Ω₁) j => f (c j))
        c0 n ns w0 adv (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ) / Fintype.card ((((MV q (Fin
        k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) ×
        (Fin ns → (Fin P → Ω₁)))) × (Fin ns → Ch)) + ((ns * ⌊(sharp μ) * Fintype.card (Fin P →
            Ω₁)⌋₊ * ns + (qh + 1) * ⌊(sharp μ) *
          Fintype.card (Fin P → Ω₁)⌋₊ * ns : ℕ) : ℝ) / Fintype.card (Fin P →
        Ω₁) + ((qh * ⌊(sharp μ) * Fintype.card (Fin P → Ω₁)⌋₊ * ns : ℕ) : ℝ) /
        Fintype.card (Fin P → Ω₁) + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n
        : ℕ) : ℝ)) / Fintype.card S) :
    X ≤ (mixQ T Q (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)
        → Ch) × (Ω0 × (Fin n → S))) × (Fin ns → Ch)) (v : Fin ns × Fin P → α) => gameEvS ch A (C
        (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ)
        zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q
        % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ =>
        eP) γ' (fun j => f (c0 j)) n ns w0 adv (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))),
        x.2)) + (1 / 2 : ℝ) ^ 74) + ((ns * ns + (qh + 1) * ns
        : ℕ) : ℝ) * (sharp μ) + ((qh * ns : ℕ) : ℝ) * (sharp μ) + ((((qh
        + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  have hι : Fintype.card (Fin ns × Fin P) ≤ 1152 * 2 ^ 20 := by
    simpa using hk
  have hιP : Fintype.card (Fin P) ≤ 1152 * 2 ^ 20 := by
    simpa using hkP
  have hε : (0 : ℝ) ≤ sharp μ := sharp_nonneg hμ0
  have hcard : (0 : ℝ) < Fintype.card (Fin P → Ω₁) := by exact_mod_cast Fintype.card_pos
  have hmcle : ((⌊(sharp μ) * Fintype.card (Fin P → Ω₁)⌋₊ : ℕ) : ℝ)
      ≤ (sharp μ) * Fintype.card (Fin P → Ω₁) :=
    Nat.floor_le (mul_nonneg hε hcard.le)
  simp only [gameEvS_map] at h
  refine h.trans ?_
  have d2 := draw_via (X := (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)
      → Ch) × (Ω0 × (Fin n → S))) × (Fin ns → Ch))
    (Y := (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 ×
        (Fin n → S)) × (Fin ns → Fin P → Ω₁))) × (Fin ns → Ch))
    ⟨fun y => (((y.1.1, y.1.2.1), y.2), fun p => y.1.2.2 p.1 p.2),
      fun z => ((z.1.1.1, (z.1.1.2, fun s j => z.2 (s, j))), z.1.2),
      fun _ => rfl, fun _ => rfl⟩ f T hT Q hQ hQ1 hx hι
    (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (Ω0 ×
        (Fin n → S))) × (Fin ns → Ch))
            (v : Fin ns × Fin P → α) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ'
            (fun j => f (c0 j)) n ns w0 adv
            (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))), x.2))
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · exact sub_le_iff_le_add'.mp (abs_le.mp d2).2
  · have e : ((ns * ⌊(sharp μ) * Fintype.card (Fin P → Ω₁)⌋₊ * ns
          + (qh + 1) * ⌊(sharp μ) * Fintype.card (Fin P → Ω₁)⌋₊ * ns : ℕ) : ℝ)
        = ((ns * ns + (qh + 1) * ns : ℕ) : ℝ)
          * (⌊(sharp μ) * Fintype.card (Fin P → Ω₁)⌋₊ : ℕ) := by
      push_cast
      ring
    rw [e, div_le_iff₀ hcard, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmcle (Nat.cast_nonneg _)
  · have e : ((qh * ⌊(sharp μ) * Fintype.card (Fin P → Ω₁)⌋₊ * ns : ℕ) : ℝ)
        = ((qh * ns : ℕ) : ℝ)
          * (⌊(sharp μ) * Fintype.card (Fin P → Ω₁)⌋₊ : ℕ) := by
      push_cast
      ring
    rw [e, div_le_iff₀ hcard, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmcle (Nat.cast_nonneg _)

end final

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch S Kx ι : Type} [Fintype S]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty S]
  {Qh Ch' K ιh : Type} [Fintype Qh] [Fintype Ch'] [Nonempty Ch'] [Fintype K] [Nonempty K]
  [Fintype ιh] {P : ℕ}

open Polynomial in
/-- `hd_all` before forking. -/
theorem hd_all_st (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : (ιh → Ch') → MV q (Fin k × Fin N)) (sk : (ιh → Ch') → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (lvl : Rho → ℕ) (D : ℕ)
    (un : Rho → Rho → Rho) (hun : ∀ a b, un a (step a b) = b) (hD : lvl ρ0 < D)
    (nk : MV q (Fin k × Fin N) → Rho → Kx)
    (hbs : 0 ≤ bs) (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP (step a b) = sP a + sP b) (heP : ∀ a b, eP (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0) (he0 : eP ρ0 = 0) (hlvl : ∀ a b, lvl (step a b) = lvl a + 1)
    {hG σ2 δ : ℝ} {NG : ℕ} {out : ℤ × ℤ → ℤ × ℤ}
    (hh : 0 < hG) (hNe : NG = 2 ^ 127) (hNG : (NG : ℝ) * hG = 1)
    (hσ : 4095 ≤ σ2) (hσ41 : σ2 ≤ 2 ^ 41) (hδ0 : 0 < δ) (hδ : δ ≤ hG)
    (hlo : ∀ c, ∀ z ∈ box NG, 0 < nsq (pt hG z) → nsq (pt hG z) < 1 →
      ymap σ2 (pt hG z) ∈ cellM δ c → out z = c)
    (hhi : ∀ z ∈ box NG, 0 < nsq (pt hG z) → nsq (pt hG z) < 1 →
      ymap σ2 (pt hG z) ∈ cellP δ (out z))
    (γ' : (Fin P → ℤ × ℤ) → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N))
    (c0 : Fin P → Pts hG NG) {R : ℕ} (c0L : Fin P → Fin R → Box NG)
    (hc0 : ∀ j, firstAcc (decG hG NG) (c0L j) = some (c0 j)) (d : ℤ × ℤ)
    (n ns qh m mk : ℕ) (x0 : S) (hkP : P ≤ 1152 * 2 ^ 20) (hk : ns * P ≤ 1152 * 2 ^ 20)
    (μ : ℝ) (hμ0 : 0 ≤ μ)
    (aH : MV q (Fin k × Fin N) → AdvH Qh Ch' (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin
        N))
      Ch Kx ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmk : ∀ ω par v, (Finset.univ.filter fun y : S =>
      nk (t ω) (step par (g y)) = v).card ≤ mk)
    (hμ : ∀ M w, ∑ g ∈ (Fintype.piFinset fun _ : Fin P => boxI M).filter
        (fun g => rndV q Pw midw (A (γ' g).1 + (γ' g).2) = w), ∏ j, Qid σ2 (g j) ≤ μ)
    (hfit : ∀ Gh key, (rsv Gh (aH key)).paths n) (hq : ∀ Gh key, (rsv Gh (aH key)).asks qh)
    (hs : ∀ Gh key, (rsv Gh (aH key)).signs ns) (qH : ℕ) (hqH : ∀ key, (aH key).hards qH)
    (xs : K → ιh → Qh) (hx : ∀ κ, Function.Injective (xs κ))
    (hpt : ∀ κ κ' i j, xs κ i = xs κ' j → κ = κ')
    (e0 : (ιh → Ch') → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) :
    ∃ (Gh0 : Qh → Ch') (M : ℕ), ((∀ ω : Pts hG NG, out ω.1 ∈ boxI M) ∧
        1 - ∑ c ∈ boxI M, Qid σ2 c ≤ (1 / 2 : ℝ) ^ 253) ∧
    hardPr (K := K) (fun (Gh : Qh → Ch') (G : MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin
        N) → Ch) (cn : Fin ns → Fin P → Fin R → Box NG) (sd : Fin n → S) (ys : ιh → Ch') =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))) ×
            List Rho × List (Msg × Rho) => (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉
              o.2.2 ∧ verify (ch ∘
            G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (pairSemi (Pw : ℝ)
            (Nat.cast_nonneg _)) B (pkU A sP eP (t ys) o.1.2.1) (enc o.1.1 none) o.1.2.2) (runC
              (sysS g ch A
            (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP
            (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str
            c0L ns cn i)) n sd) G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0 [])
        ∨ ¬ ∃ V', InvC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys)
            (sk ys) ρ0 (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL
            hG NG out d (c j)) (str c0L ns cn i)) n sd) (nk (t ys)) lvl D ρ0 (tabC (sysS g ch A (C
            (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP (t
            ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L
            ns cn i)) n sd) G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0) (runC
            (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0
            (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d
            (c j)) (str c0L ns cn i)) n sd) G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ =>
            none) [] 0 []).2.1 V') xs
      ≤ (mixQ (boxI M) (Qid σ2) (fun (x : (((MV q
          (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((ιh → Ch') ×
          (Fin n → S))) × (Fin ns → Ch)) (v : Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C (Pt : ZMod
          q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one)
          (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ))
          * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ'
          (fun j => out (c0 j).1) n ns w0 (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key))
          (fun _ => none) []) (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))), x.2)) + (1 / 2 :
              ℝ) ^ 74) + ((ns * ns + (qh
          + 1) * ns : ℕ) : ℝ) * (sharp μ) + ((qh * ns : ℕ) : ℝ) * (sharp μ) + ((((qh + n + 1) * m *
            n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) /
          Fintype.card S
        + ((ns * P : ℕ) : ℝ) * (1 / 4 : ℝ) ^ R
        + (qH : ℝ) / Fintype.card K
        + (((n + n + 1) * mk * n : ℕ) : ℝ) / Fintype.card S := by
  obtain ⟨hne, M, hT, hQ, hQ1, hxx, hrest⟩ := grid_facts hh hNe hNG hσ hσ41 hδ0 hδ hlo hhi
  obtain ⟨a0⟩ := id hne
  have hNr : (NG : ℝ) = 2 ^ 127 := by rw [hNe]; norm_num
  have hh6 : hG ≤ 1 / 1000000 := by
    have e : hG = 1 / 2 ^ 127 := by
      rw [hNr] at hNG
      field_simp
      linarith
    rw [e]
    norm_num
  have hLne : Nonempty (Fin R → Box NG) := ⟨fun _ => embG hG NG a0⟩
  have hKf : ∀ a, (univ.filter fun s : Fin R → Box NG => firstAcc (decG hG NG) s = some a).card
      = (univ.filter fun s : Fin R → Box NG => firstAcc (decG hG NG) s = some a0).card :=
    fun a => fib_eq (decG_iff hG NG) a a0
  obtain ⟨Gh0, hF⟩ := hard_game (K := K) xs hx hpt _
    (fun (G : MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch) (cn : Fin ns → Fin P →
        Fin R → Box NG) (sd : Fin n → S) (ys : ιh → Ch') =>
      (runT (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0
          (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d
          (c j)) (str c0L ns cn i)) n sd) G (nk (t ys)) lvl D ρ0 (fun o : (Msg × Rho × ((ZMod q)[X]
          × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
            (o.1.2.1
          = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧ verify (ch ∘ G) A (C (Pt : ZMod q))
            (rtV q Pt
          midt) (rndV q Pw midw) (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pkU A sP eP (t ys)
          o.1.2.1) (enc o.1.1 none) o.1.2.2) (aH (t ys)) (fun _ => none) [] 0 []))
    (fun Gh G cn sd ys => runT_trF _ _ _ _ _ _ _ Gh _ _ _ _ _) qH
    (fun G cn sd ys => runT_fits _ _ _ _ _ _ _ _ _ (hqH _) _ _ _ _)
  refine ⟨Gh0, M, ⟨hT, hrest⟩, ?_⟩
  have hKd := hd_kdf_st (τ := τ) (Coin := Fin P → Pts hG NG) g ch hch A B bs be hPt hmidt hqt hPw
    hmidw hqw enc henc ρ0 t sk sP eP step lvl D un hun hD nk hbs hbe hsP heP hs0 he0 hlvl
    (γ' ∘ fun (c : Fin P → Pts hG NG) j => (fun ω : Pts hG NG => out ω.1) (c j)) c0 n ns qh m
    ⌊(sharp μ) * Fintype.card (Fin P → Pts hG NG)⌋₊ x0
    (fun key => rsv Gh0 (aH key)) hgood hpk0 hm
    (draw_mc A (fun ω : Pts hG NG => out ω.1) (boxI M) hT (Qid σ2) hQ hQ1 hxx γ' hkP μ hμ0
      (hμ M))
    (hfit Gh0) (hq Gh0) (hs Gh0) e0 ht w0
  have hDr := rhs_draw_st g ch A (fun ω : Pts hG NG => out ω.1) (boxI M) hT (Qid σ2) hQ hQ1 hxx γ'
    hkP μ hμ0 (hμ M) B bs be enc ρ0 t sk sP eP step lvl D c0 n ns qh m hk e0 w0
    (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) _ hKd
  refine le_trans (hardPr_or _ _ xs) (add_le_add ?_ ?_)
  · refine le_trans hF (add_le_add (le_trans (loop_runs (firstAcc (decG hG NG))
        (univ.filter fun s : Fin R → Box NG => firstAcc (decG hG NG) s = some a0).card
        (fun a => by
          convert hKf a using 2
          ext s
          simp only [mem_filter, mem_univ, true_and]) _ _ ?_)
      (add_le_add hDr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))) le_rfl)
    · intro H ω c' c sd hc hp
      have e : (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns c' i))
          = fun i => (γ' ∘ fun c j => out (c j).1) (str c0 ns c i) := by
        funext i
        show γ' (fun j => outL hG NG out d (str c0L ns c' i j))
          = γ' (fun j => out (str c0 ns c i j).1)
        congr 1
        funext j
        unfold str
        split_ifs with hi
        · simp [outL, hc ⟨i, hi⟩ j]
        · simp [outL, hc0 j]
      dsimp only at hp ⊢
      rw [e] at hp
      exact hp
    · convert loop_frac hh hh6 hNG R using 3
  · refine hardPr_fib _ xs (Fintype.card S) ((n + n + 1) * mk * n) Fintype.card_pos
      (fun Gh G cn κ => ?_)
    have w := walk_fib g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc ρ0
      (t fun i => Gh (xs κ i)) (sk fun i => Gh (xs κ i))
      (pkU A sP eP (t fun i => Gh (xs κ i))) sP step un hun (nk (t fun i => Gh (xs κ i))) lvl D
      hD (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns cn i)) n mk x0 G
      (rsv Gh (aH (t fun i => Gh (xs κ i)))) (hmk _) (hfit Gh _)
    rw [Fintype.card_fun, Fintype.card_fin]
    convert w using 3
    ext f
    simp only [mem_filter, mem_univ, true_and]

open Polynomial in
/-- `hd_all_mu` before forking. -/
theorem hd_all_mu_st (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : (ιh → Ch') → MV q (Fin k × Fin N)) (sk : (ιh → Ch') → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (lvl : Rho → ℕ) (D : ℕ)
    (un : Rho → Rho → Rho) (hun : ∀ a b, un a (step a b) = b) (hD : lvl ρ0 < D)
    (nk : MV q (Fin k × Fin N) → Rho → Kx)
    (hbs : 0 ≤ bs) (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP (step a b) = sP a + sP b) (heP : ∀ a b, eP (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0) (he0 : eP ρ0 = 0) (hlvl : ∀ a b, lvl (step a b) = lvl a + 1)
    {hG σ2 δ : ℝ} {NG : ℕ} {out : ℤ × ℤ → ℤ × ℤ}
    (hh : 0 < hG) (hNe : NG = 2 ^ 127) (hNG : (NG : ℝ) * hG = 1)
    (hσ : 4095 ≤ σ2) (hσ41 : σ2 ≤ 2 ^ 41) (hδ0 : 0 < δ) (hδ : δ ≤ hG)
    (hlo : ∀ c, ∀ z ∈ box NG, 0 < nsq (pt hG z) → nsq (pt hG z) < 1 →
      ymap σ2 (pt hG z) ∈ cellM δ c → out z = c)
    (hhi : ∀ z ∈ box NG, 0 < nsq (pt hG z) → nsq (pt hG z) < 1 →
      ymap σ2 (pt hG z) ∈ cellP δ (out z))
    (γ' : (Fin P → ℤ × ℤ) → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N))
    (c0 : Fin P → Pts hG NG) {R : ℕ} (c0L : Fin P → Fin R → Box NG)
    (hc0 : ∀ j, firstAcc (decG hG NG) (c0L j) = some (c0 j)) (d : ℤ × ℤ)
    (n ns qh m mk : ℕ) (x0 : S) (hkP : P ≤ 1152 * 2 ^ 20) (hk : ns * P ≤ 1152 * 2 ^ 20)
    (aH : MV q (Fin k × Fin N) → AdvH Qh Ch' (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin
        N))
      Ch Kx ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmk : ∀ ω par v, (Finset.univ.filter fun y : S =>
      nk (t ω) (step par (g y)) = v).card ≤ mk)
    (hfit : ∀ Gh key, (rsv Gh (aH key)).paths n) (hq : ∀ Gh key, (rsv Gh (aH key)).asks qh)
    (hs : ∀ Gh key, (rsv Gh (aH key)).signs ns) (qH : ℕ) (hqH : ∀ key, (aH key).hards qH)
    (xs : K → ιh → Qh) (hx : ∀ κ, Function.Injective (xs κ))
    (hpt : ∀ κ κ' i j, xs κ i = xs κ' j → κ = κ')
    (e0 : (ιh → Ch') → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N))
    {Ja Jb : Type} [Fintype Ja] [Fintype Jb] [DecidableEq Ja] [DecidableEq Jb]
    (e : Ja ⊕ Jb ≃ Fin P) (Rm : (Ja → ℤ × ℤ) → MV q (Fin ℓ × Fin N))
    (Em : (Jb → ℤ × ℤ) → MV q (Fin k × Fin N)) (i1 i2 : Jb → Fin k × Fin N)
    (hE1 : ∀ b j, Em b (i1 j) = ((b j).1 : ZMod q))
    (hE2 : ∀ b j, Em b (i2 j) = ((b j).2 : ZMod q))
    (hγ : ∀ g, γ' g = (Rm fun i => g (e (Sum.inl i)), Em fun j => g (e (Sum.inr j))))
    (H : ℕ) (hH : 2 * H + 1 ≤ q) :
    ∃ (Gh0 : Qh → Ch') (M : ℕ), ((∀ ω : Pts hG NG, out ω.1 ∈ boxI M) ∧
        1 - ∑ c ∈ boxI M, Qid σ2 c ≤ (1 / 2 : ℝ) ^ 253) ∧
        hardPr (K := K) (fun (Gh : Qh → Ch') (G : MV q (Fin k × Fin N) ×
        MsgB × MV (q / Pw) (Fin k × Fin N) → Ch) (cn : Fin ns → Fin P → Fin R → Box NG) (sd : Fin n
        → S) (ys : ιh → Ch') => (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q /
        Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) => (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧
          (o.1.1, o.1.2.1) ∉
        o.2.2 ∧ verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (pairSemi (Pw
        : ℝ) (Nat.cast_nonneg _)) B (pkU A sP eP (t ys) o.1.2.1) (enc o.1.1 none) o.1.2.2) (runC
          (sysS g ch A
        (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP (t
        ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns
        cn i)) n sd) G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0 []) ∨ ¬ ∃ V',
        InvC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0
        (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c
        j)) (str c0L ns cn i)) n sd) (nk (t ys)) lvl D ρ0 (tabC (sysS g ch A (C (Pt : ZMod q)) (rtV
        q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP (t ys)) sP step (okD lvl D
        ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns cn i)) n sd) G (nk (t
        ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0) (runC (sysS g ch A (C (Pt : ZMod
        q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP (t ys)) sP step
        (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns cn i)) n sd)
        G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0 []).2.1 V') xs ≤ (mixQ
            (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q
        / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((ιh → Ch') × (Fin n → S))) × (Fin ns → Ch)) (v :
        Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
        (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ *
        (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD
        lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0 (fun key =>
        flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) (t x.1.2.1) ((x.1.1,
        (x.1.2, fun s j => v (s, j))), x.2)) + (1 / 2 : ℝ) ^ 74) + ((ns * ns + (qh + 1) * ns : ℕ) :
            ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card
          Jb)) + ((qh * ns : ℕ) : ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card Jb)) + ((((qh + n + 1)
            * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) /
        Fintype.card S + ((ns * P : ℕ) : ℝ) * (1 / 4 : ℝ) ^ R + (qH : ℝ) / Fintype.card K + (((n +
        n + 1) * mk * n : ℕ) : ℝ) / Fintype.card S := by
  have hσ0 : 0 < σ2 := by linarith
  have hmu : ∀ M w, ∑ g ∈ (Fintype.piFinset fun _ : Fin P => boxI M).filter
      (fun g => rndV q Pw midw (A (γ' g).1 + (γ' g).2) = w), ∏ j, Qid σ2 (g j)
        ≤ rhoMu Pw H σ2 ^ Fintype.card Jb := by
    intro M w
    simp only [hγ]
    exact mu_le hσ0 hPw (by omega) hqw H M hH e (fun a => A (Rm a)) Em i1 i2 hE1 hE2 w
  exact hd_all_st g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP step lvl D
      un
      hun hD nk hbs hbe hsP heP hs0 he0 hlvl hh hNe hNG hσ hσ41 hδ0 hδ hlo hhi γ' c0 c0L hc0 d n ns
      qh m mk x0 hkP hk (rhoMu Pw H σ2 ^ Fintype.card Jb) (pow_nonneg (rhoMu_nonneg Pw H hσ0) _) aH
      hgood hpk0 hm hmk hmu hfit hq hs qH hqH xs hx hpt e0 ht w0

open Polynomial in
/-- `hd_all_seed` before forking. -/
theorem hd_all_seed_st (g : S → Rho)
    (ch : Ch →
    (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ →
    (ZMod q)[X],
    (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q
    (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q
    (Fin k × Fin N))
    (B bs be : ℝ)
    (hPt : 0 < Pt)
    (hmidt : 2 * midt = Pt)
    (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw)
    (hmidw : 2 * midw = Pw)
    (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho)
    (t :
    (ιh → Ch') → MV q
    (Fin k × Fin N))
    (sk :
    (ιh → Ch') → MV q
    (Fin ℓ × Fin N))
    (sP : Rho → MV q
    (Fin ℓ × Fin N))
    (eP : Rho → MV q
    (Fin k × Fin N))
    (step : Rho → Rho → Rho)
    (lvl : Rho → ℕ)
    (D : ℕ)
    (un : Rho → Rho → Rho)
    (hun : ∀ a b, un a
    (step a b) = b)
    (hD : lvl ρ0 < D)
    (nk : MV q
    (Fin k × Fin N) → Rho → Kx)
    (hbs : 0 ≤ bs)
    (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP
    (step a b) = sP a + sP b)
    (heP : ∀ a b, eP
    (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0)
    (he0 : eP ρ0 = 0)
    (hlvl : ∀ a b, lvl
    (step a b) = lvl a + 1)
    {hG σ2 δ : ℝ}
    {NG : ℕ}
    {out : ℤ × ℤ → ℤ × ℤ}
    (hh : 0 < hG)
    (hNe : NG = 2 ^ 127)
    (hNG :
    (NG : ℝ) * hG = 1)
    (hσ : 4095 ≤ σ2)
    (hσ41 : σ2 ≤ 2 ^ 41)
    (hδ0 : 0 < δ)
    (hδ : δ ≤ hG)
    (hlo : ∀ c, ∀ z ∈ box NG, 0 < nsq
    (pt hG z) → nsq
    (pt hG z) < 1 → ymap σ2
    (pt hG z) ∈ cellM δ c → out z = c)
    (hhi : ∀ z ∈ box NG, 0 < nsq
    (pt hG z) → nsq
    (pt hG z) < 1 → ymap σ2
    (pt hG z) ∈ cellP δ
    (out z))
    (γ' :
    (Fin P → ℤ × ℤ) → MV q
    (Fin ℓ × Fin N) × MV q
    (Fin k × Fin N))
    (c0 : Fin P → Pts hG NG)
    {R : ℕ}
    (c0L : Fin P → Fin R → Box NG)
    (hc0 : ∀ j, firstAcc
    (decG hG NG)
    (c0L j) = some
    (c0 j))
    (d : ℤ × ℤ)
    (n ns qh mk : ℕ)
    (x0 : S)
    (hkP : P ≤ 1152 * 2 ^ 20)
    (hk : ns * P ≤ 1152 * 2 ^ 20)
    (aH : MV q
    (Fin k × Fin N) → AdvH Qh Ch'
    (MV q
    (Fin k × Fin N) × MsgB × MV
    (q / Pw)
    (Fin k × Fin N)) Ch Kx ι Rho
    ((ZMod q)[X] × MV q
    (Fin ℓ × Fin N) × MV
    (q / Pw)
    (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP
    (g y)‖ ≤ bs ∧ ‖eP
    (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP
    (t ω) ρ0 = t ω)
    (hfit : ∀ Gh key,
    (rsv Gh
    (aH key)).paths n)
    (hq : ∀ Gh key,
    (rsv Gh
    (aH key)).asks qh)
    (hs : ∀ Gh key,
    (rsv Gh
    (aH key)).signs ns)
    (qH : ℕ)
    (hqH : ∀ key,
    (aH key).hards qH)
    (xs : K → ιh → Qh)
    (hx : ∀ κ, Function.Injective
    (xs κ))
    (hpt : ∀ κ κ' i j, xs κ i = xs κ' j → κ = κ')
    (e0 :
    (ιh → Ch') → MV q
    (Fin k × Fin N))
    (ht : ∀ ω, t ω = A
    (sk ω) + e0 ω)
    (w0 : MV
    (q / Pw)
    (Fin k × Fin N))
    {Ja Jb : Type} [Fintype Ja] [Fintype Jb] [DecidableEq Ja] [DecidableEq Jb]
    (e : Ja ⊕ Jb ≃ Fin P)
    (Rm :
    (Ja → ℤ × ℤ) → MV q
    (Fin ℓ × Fin N))
    (Em :
    (Jb → ℤ × ℤ) → MV q
    (Fin k × Fin N))
    (i1 i2 : Jb → Fin k × Fin N)
    (hE1 : ∀ b j, Em b
    (i1 j) =
    ((b j).1 : ZMod q))
    (hE2 : ∀ b j, Em b
    (i2 j) =
    ((b j).2 : ZMod q))
    (hγ : ∀ g, γ' g =
    (Rm fun i => g
    (e
    (Sum.inl i)), Em fun j => g
    (e
    (Sum.inr j))))
    (H : ℕ)
    (hH : 2 * H + 1 ≤ q)
    {σt2 : ℝ} {outT : ℤ × ℤ → ℤ × ℤ} (hσt : 4095 ≤ σt2) (hσt41 : σt2 ≤ 2 ^ 41)
    (hloT : ∀ c, ∀ z ∈ box NG, 0 < nsq (pt hG z) → nsq (pt hG z) < 1 →
      ymap σt2 (pt hG z) ∈ cellM δ c → outT z = c)
    (hhiT : ∀ z ∈ box NG, 0 < nsq (pt hG z) → nsq (pt hG z) < 1 →
      ymap σt2 (pt hG z) ∈ cellP δ (outT z))
    {Ta Tb Cc : Type} [Fintype Ta] [Fintype Tb]
    (emb : S → (Ta ⊕ Tb → Pts hG NG)) (cS : ℕ)
    (hemb : ∀ f, (Finset.univ.filter fun y => emb y = f).card ≤ cS)
    (Rt : (Ta → ℤ × ℤ) → MV q (Fin ℓ × Fin N)) (Et : (Tb → ℤ × ℤ) → MV q (Fin k × Fin N))
    (j1 j2 : Tb → Fin k × Fin N)
    (hEt1 : ∀ b j, Et b (j1 j) = ((b j).1 : ZMod q))
    (hEt2 : ∀ b j, Et b (j2 j) = ((b j).2 : ZMod q))
    (hgs : ∀ y, sP (g y) = Rt fun i => outT (emb y (Sum.inl i)).1)
    (hge : ∀ y, eP (g y) = Et fun j => outT (emb y (Sum.inr j)).1)
    (cc : S → Cc) (fk : Kx → Cc) (hfk : ∀ key par y, fk (nk key (step par (g y))) = cc y)
    (hcc : ∀ c, (Finset.univ.filter fun y => cc y = c).card ≤ mk) :
    ∃ (Gh0 : Qh → Ch') (M : ℕ), ((∀ ω : Pts hG NG, out ω.1 ∈ boxI M) ∧
        1 - ∑ c ∈ boxI M, Qid σ2 c ≤ (1 / 2 : ℝ) ^ 253) ∧
        hardPr (K := K) (fun (Gh : Qh → Ch') (G : MV q (Fin k × Fin N) ×
        MsgB × MV (q / Pw) (Fin k × Fin N) → Ch) (cn : Fin ns → Fin P → Fin R → Box NG) (sd : Fin n
        → S) (ys : ιh → Ch') => (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q /
        Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) => (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧
          (o.1.1, o.1.2.1) ∉
        o.2.2 ∧ verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (pairSemi (Pw
        : ℝ) (Nat.cast_nonneg _)) B (pkU A sP eP (t ys) o.1.2.1) (enc o.1.1 none) o.1.2.2) (runC
          (sysS g ch A
        (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP (t
        ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns
        cn i)) n sd) G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0 []) ∨ ¬ ∃ V',
        InvC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0
        (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c
        j)) (str c0L ns cn i)) n sd) (nk (t ys)) lvl D ρ0 (tabC (sysS g ch A (C (Pt : ZMod q)) (rtV
        q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP (t ys)) sP step (okD lvl D
        ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns cn i)) n sd) G (nk (t
        ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0) (runC (sysS g ch A (C (Pt : ZMod
        q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP (t ys)) sP step
        (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns cn i)) n sd)
        G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0 []).2.1 V') xs ≤ (mixQ
            (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q
        / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((ιh → Ch') × (Fin n → S))) × (Fin ns → Ch)) (v :
        Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
        (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ *
        (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD
        lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0 (fun key =>
        flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) (t x.1.2.1) ((x.1.1,
        (x.1.2, fun s j => v (s, j))), x.2)) + (1 / 2 : ℝ) ^ 74) + ((ns * ns + (qh + 1) * ns : ℕ) :
            ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card
          Jb)) + ((qh * ns : ℕ) : ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card Jb)) + ((((qh + n + 1)
            * (mSeed cS (Fintype.card (Pts hG NG)) (Fintype.card Ta +
        Fintype.card Tb) (Fintype.card Tb) (Real.sqrt ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey H σt2))) *
        n : ℕ) : ℝ) + 2 * (((qh + n + 1) * (mSeed cS (Fintype.card (Pts hG NG)) (Fintype.card Ta +
        Fintype.card Tb) (Fintype.card Tb) (Real.sqrt ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey H σt2))) *
        n : ℕ) : ℝ)) / Fintype.card S + ((ns * P : ℕ) : ℝ) * (1 / 4 : ℝ) ^ R + (qH : ℝ) /
        Fintype.card K + (((n + n + 1) * mk * n : ℕ) : ℝ) / Fintype.card S := by
  have hσt0 : 0 < σt2 := by linarith
  obtain ⟨hne, MT, hT, hQ, _, hxx, -⟩ := grid_facts hh hNe hNG hσt hσt41 hδ0 hδ hloT hhiT
  have hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ mSeed cS (Fintype.card (Pts hG NG))
          (Fintype.card Ta + Fintype.card Tb) (Fintype.card Tb) (Real.sqrt ((1 + (1 / 2 : ℝ) ^ 178)
          * rhoKey H σt2)) :=
    fun ω par v => hm_seed A sP eP g step hsP heP (fun ω : Pts hG NG => outT ω.1) MT _
      (Real.sqrt_nonneg _) hT (res_law _ hσt0 H MT hH hT hQ hxx) emb cS hemb Rt Et j1 j2 hEt1
      hEt2 hgs hge (t ω) par v
  exact hd_all_mu_st g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP step lvl
      D
      un hun hD nk hbs hbe hsP heP hs0 he0 hlvl hh hNe hNG hσ hσ41 hδ0 hδ hlo hhi γ' c0 c0L hc0 d n
      ns qh (mSeed cS (Fintype.card (Pts hG NG)) (Fintype.card Ta + Fintype.card Tb) (Fintype.card
      Tb) (Real.sqrt ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey H σt2))) mk x0 hkP hk aH hgood hpk0 hm (fun
      ω par v => hmk_cc nk g step cc fk hfk mk hcc (t ω) par v) hfit hq hs qH hqH xs hx hpt e0 ht
      w0 e Rm Em i1 i2 hE1 hE2 hγ H hH

open Polynomial in
/-- `hd_all_retry` before forking. -/
theorem hd_all_retry_st (g : S → Rho)
    (ch : Ch →
    (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ →
    (ZMod q)[X],
    (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q
    (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q
    (Fin k × Fin N))
    (B bs be : ℝ)
    (hPt : 0 < Pt)
    (hmidt : 2 * midt = Pt)
    (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw)
    (hmidw : 2 * midw = Pw)
    (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho)
    (t :
    (ιh → Ch') → MV q
    (Fin k × Fin N))
    (sk :
    (ιh → Ch') → MV q
    (Fin ℓ × Fin N))
    (sP : Rho → MV q
    (Fin ℓ × Fin N))
    (eP : Rho → MV q
    (Fin k × Fin N))
    (step : Rho → Rho → Rho)
    (lvl : Rho → ℕ)
    (D : ℕ)
    (un : Rho → Rho → Rho)
    (hun : ∀ a b, un a
    (step a b) = b)
    (hD : lvl ρ0 < D)
    (nk : MV q
    (Fin k × Fin N) → Rho → Kx)
    (hbs : 0 ≤ bs)
    (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP
    (step a b) = sP a + sP b)
    (heP : ∀ a b, eP
    (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0)
    (he0 : eP ρ0 = 0)
    (hlvl : ∀ a b, lvl
    (step a b) = lvl a + 1)
    {hG σ2 δ : ℝ}
    {NG : ℕ}
    {out : ℤ × ℤ → ℤ × ℤ}
    (hh : 0 < hG)
    (hNe : NG = 2 ^ 127)
    (hNG :
    (NG : ℝ) * hG = 1)
    (hσ : 4095 ≤ σ2)
    (hσ41 : σ2 ≤ 2 ^ 41)
    (hδ0 : 0 < δ)
    (hδ : δ ≤ hG)
    (hlo : ∀ c, ∀ z ∈ box NG, 0 < nsq
    (pt hG z) → nsq
    (pt hG z) < 1 → ymap σ2
    (pt hG z) ∈ cellM δ c → out z = c)
    (hhi : ∀ z ∈ box NG, 0 < nsq
    (pt hG z) → nsq
    (pt hG z) < 1 → ymap σ2
    (pt hG z) ∈ cellP δ
    (out z))
    (γ' :
    (Fin P → ℤ × ℤ) → MV q
    (Fin ℓ × Fin N) × MV q
    (Fin k × Fin N))
    (c0 : Fin P → Pts hG NG)
    {R : ℕ}
    (c0L : Fin P → Fin R → Box NG)
    (hc0 : ∀ j, firstAcc
    (decG hG NG)
    (c0L j) = some
    (c0 j))
    (d : ℤ × ℤ)
    (n ns qh mk : ℕ)
    (x0 : S)
    (hkP : P ≤ 1152 * 2 ^ 20)
    (hk : ns * P ≤ 1152 * 2 ^ 20)
    (aH : MV q
    (Fin k × Fin N) → AdvH Qh Ch'
    (MV q
    (Fin k × Fin N) × MsgB × MV
    (q / Pw)
    (Fin k × Fin N)) Ch Kx ι Rho
    ((ZMod q)[X] × MV q
    (Fin ℓ × Fin N) × MV
    (q / Pw)
    (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP
    (g y)‖ ≤ bs ∧ ‖eP
    (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP
    (t ω) ρ0 = t ω)
    (hfit : ∀ Gh key,
    (rsv Gh
    (aH key)).paths n)
    (hq : ∀ Gh key,
    (rsv Gh
    (aH key)).asks qh)
    (hs : ∀ Gh key,
    (rsv Gh
    (aH key)).signs ns)
    (qH : ℕ)
    (hqH : ∀ key,
    (aH key).hards qH)
    (xs : K → ιh → Qh)
    (hx : ∀ κ, Function.Injective
    (xs κ))
    (hpt : ∀ κ κ' i j, xs κ i = xs κ' j → κ = κ')
    (e0 :
    (ιh → Ch') → MV q
    (Fin k × Fin N))
    (ht : ∀ ω, t ω = A
    (sk ω) + e0 ω)
    (w0 : MV
    (q / Pw)
    (Fin k × Fin N))
    {Ja Jb : Type} [Fintype Ja] [Fintype Jb] [DecidableEq Ja] [DecidableEq Jb]
    (e : Ja ⊕ Jb ≃ Fin P)
    (Rm :
    (Ja → ℤ × ℤ) → MV q
    (Fin ℓ × Fin N))
    (Em :
    (Jb → ℤ × ℤ) → MV q
    (Fin k × Fin N))
    (i1 i2 : Jb → Fin k × Fin N)
    (hE1 : ∀ b j, Em b
    (i1 j) =
    ((b j).1 : ZMod q))
    (hE2 : ∀ b j, Em b
    (i2 j) =
    ((b j).2 : ZMod q))
    (hγ : ∀ g, γ' g =
    (Rm fun i => g
    (e
    (Sum.inl i)), Em fun j => g
    (e
    (Sum.inr j))))
    (H : ℕ)
    (hH : 2 * H + 1 ≤ q)
    {σt2 : ℝ} {outT : ℤ × ℤ → ℤ × ℤ} (hσt : 4095 ≤ σt2) (hσt41 : σt2 ≤ 2 ^ 41)
    (hloT : ∀ c, ∀ z ∈ box NG, 0 < nsq (pt hG z) → nsq (pt hG z) < 1 →
      ymap σt2 (pt hG z) ∈ cellM δ c → outT z = c)
    (hhiT : ∀ z ∈ box NG, 0 < nsq (pt hG z) → nsq (pt hG z) < 1 →
      ymap σt2 (pt hG z) ∈ cellP δ (outT z))
    {Ta Tb Cc : Type} [Fintype Ta] [Fintype Tb]
    (emb : S → (Ta ⊕ Tb → Pts hG NG)) (cS : ℕ)
    (hemb : ∀ f, (Finset.univ.filter fun y => emb y = f).card ≤ cS)
    (Rt : (Ta → ℤ × ℤ) → MV q (Fin ℓ × Fin N)) (Et : (Tb → ℤ × ℤ) → MV q (Fin k × Fin N))
    (j1 j2 : Tb → Fin k × Fin N)
    (hEt1 : ∀ b j, Et b (j1 j) = ((b j).1 : ZMod q))
    (hEt2 : ∀ b j, Et b (j2 j) = ((b j).2 : ZMod q))
    (hgs : ∀ y, sP (g y) = Rt fun i => outT (emb y (Sum.inl i)).1)
    (hge : ∀ y, eP (g y) = Et fun j => outT (emb y (Sum.inr j)).1)
    (cc : S → Cc) (fk : Kx → Cc) (hfk : ∀ key par y, fk (nk key (step par (g y))) = cc y)
    (hcc : ∀ c, (Finset.univ.filter fun y => cc y = c).card ≤ mk)
    {E : Type} [Fintype E] [Nonempty E] (Rr : ℕ)
    (acc : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch) → (ιh → Ch') → Rho → Msg
        → ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) → Prop)
    (ex : (Fin ns → Fin P → Fin R → Box NG) → E → ℕ → Fin Rr → (MV q (Fin ℓ × Fin N) × MV q (Fin k
        × Fin N)))
    (pc : ℕ)
    (hp : ∀ G ys ρ μ, (Finset.univ.filter fun c : Fin P → Fin R → Box NG => ¬ acc G ys ρ μ (sign
        (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (pkU A sP eP (t ys) ρ) (sk ys
        + sP ρ) (enc μ none) ((γ' ∘ fun c j => outL hG NG out d (c j)) c).1 ((γ' ∘ fun c j => outL
          hG NG out d
        (c j)) c).2)).card ≤ pc) :
    ∃ (Gh0 : Qh → Ch') (M : ℕ), ((∀ ω : Pts hG NG, out ω.1 ∈ boxI M) ∧
        1 - ∑ c ∈ boxI M, Qid σ2 c ≤ (1 / 2 : ℝ) ^ 253) ∧
        hardPr (K := K) (fun (Gh : Qh → Ch') (G : MV q (Fin k × Fin N) ×
        MsgB × MV (q / Pw) (Fin k × Fin N) → Ch) (cn : (Fin ns → Fin P → Fin R → Box NG) × E) (sd :
        Fin n → S) (ys : ιh → Ch') => (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) ×
        MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) => (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈
          o.2.1) ∧
        (o.1.1, o.1.2.1) ∉ o.2.2 ∧ verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw
          midw)
        (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pkU A sP eP (t ys) o.1.2.1) (enc o.1.1 none)
          o.1.2.2) (runC
        (retrySys (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk
        ys) ρ0 (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG
        out d (c j)) (str c0L ns cn.1 i)) n sd) (fun G' => acc G' ys) Rr (ex cn.1 cn.2)) G (nk (t
        ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0 [])
        ∨ ¬ ∃ V', InvC (retrySys (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
        enc (t ys) (sk ys) ρ0 (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j
        => outL hG NG out d (c j)) (str c0L ns cn.1 i)) n sd) (fun G' => acc G' ys) Rr (ex cn.1
        cn.2)) (nk (t ys)) lvl D ρ0 (tabC (retrySys (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt)
        (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i
        => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns cn.1 i)) n sd) (fun G' => acc G'
        ys) Rr (ex cn.1 cn.2)) G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0)
        (runC (retrySys (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys)
        (sk ys) ρ0 (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG
        NG out d (c j)) (str c0L ns cn.1 i)) n sd) (fun G' => acc G' ys) Rr (ex cn.1 cn.2)) G (nk
        (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0 []).2.1 V')
        xs ≤ (mixQ
        (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕
        Fin ns) → Ch) × ((ιh → Ch') × (Fin n → S))) × (Fin ns → Ch)) (v : Fin ns × Fin P → ℤ × ℤ)
        => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q'
        := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) +
        midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ =>
        sP) (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0 (fun key => flatC un (nk key) lvl D ρ0
        (rsv Gh0 (aH key)) (fun _ => none) []) (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))),
        x.2)) + (1 / 2 : ℝ) ^ 74) + ((ns * ns + (qh +
        1) * ns : ℕ) : ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card Jb)) + ((qh * ns : ℕ)
        : ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card Jb)) + ((((qh + n + 1) * (mSeed cS
        (Fintype.card (Pts hG NG)) (Fintype.card Ta + Fintype.card Tb) (Fintype.card Tb) (Real.sqrt
        ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey H σt2))) * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * (mSeed cS
        (Fintype.card (Pts hG NG)) (Fintype.card Ta + Fintype.card Tb) (Fintype.card Tb) (Real.sqrt
        ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey H σt2))) * n : ℕ) : ℝ)) / Fintype.card S + ((ns * P : ℕ)
        : ℝ) * (1 / 4 : ℝ) ^ R + (qH : ℝ) / Fintype.card K + (((n + n + 1) * mk * n : ℕ) : ℝ) /
        Fintype.card S + ((pc * ns : ℕ) : ℝ) / Fintype.card (Fin P → Fin R → Box NG) := by
  obtain ⟨Gh0, M, hT, h⟩ := hd_all_seed_st g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc
      ρ0
      t sk
      sP eP step lvl D un hun hD nk hbs hbe hsP heP hs0 he0 hlvl hh hNe hNG hσ hσ41 hδ0 hδ hlo hhi
      γ' c0 c0L hc0 d n ns qh mk x0 hkP hk aH hgood hpk0 hfit hq hs qH hqH xs hx hpt e0 ht w0
      e Rm Em i1 i2 hE1 hE2 hγ H hH hσt hσt41 hloT hhiT emb cS hemb Rt Et j1 j2 hEt1 hEt2 hgs hge
      cc fk hfk hcc
  have : Nonempty (Fin P → Fin R → Box NG) := ⟨c0L⟩
  have : Nonempty (Fin ns → Fin P → Fin R → Box NG) := ⟨fun _ => c0L⟩
  refine ⟨Gh0, M, hT, le_trans (hardPr_retry _ _ (fun Gh G cn sd ys => failC (sysS g ch A (C (Pt :
      ZMod
      q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys) (sk ys) ρ0 (pkU A sP eP (t ys)) sP step (okD
      lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns cn i)) n sd) (acc G
      ys) G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0) xs ?_ (Fintype.card
      (Fin P → Fin R → Box NG)) (pc * ns) Fintype.card_pos ?_) (add_le_add h le_rfl)⟩
  · intro Gh G cn sd ys hW
    by_cases hf : failC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ys)
        (sk ys) ρ0 (pkU A sP eP (t ys)) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG
        NG out d (c j)) (str c0L ns cn.1 i)) n sd) (acc G ys) G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t
        ys))) (fun _ => none) [] 0
    · exact Or.inr hf
    · refine Or.inl ?_
      rw [retry_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf, retry_tab _ _ _ _ _ _ _ _ _ _ _ _ _ hf] at hW
      exact hW
  · intro Gh G sd κ
    have hc := fail_count_map (m := ns) (fun f => (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt)
        (rndV q Pw midw) enc (t (fun i => Gh (xs κ i))) (sk (fun i => Gh (xs κ i))) ρ0 (pkU A sP eP
        (t (fun i => Gh (xs κ i)))) sP step (okD lvl D ρ0) (fun i => (γ' ∘ fun c j => outL hG NG
        out d (c j)) (str c0L ns f i)) n sd)) (γ' ∘ fun c j => outL hG NG out d (c j)) c0L (str ρ0
        n (g ∘ sd)) step (fun ρ μ c => sign (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw
        midw) (pkU A sP eP (t (fun i => Gh (xs κ i))) ρ) (sk (fun i => Gh (xs κ i)) + sP ρ) (enc μ
          none)
        c.1
        c.2) G (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (acc G (fun i => Gh
        (xs κ i))) (nk (t (fun i => Gh (xs κ i)))) lvl D ρ0 pc (hp G _) (rsv Gh (aH (t (fun i => Gh
        (xs κ i))))) (hs Gh _) (fun _ => none) []
    have e : Fintype.card (Fin ns → Fin P → Fin R → Box NG) = Fintype.card (Fin P → Fin R → Box NG)
        ^ ns := by simp
    rw [e]
    exact hc

end final

#print axioms hd_le_hmlwe_st
#print axioms hd_final2_st

#print axioms hd_kdf_st
#print axioms rhs_draw_st
#print axioms hd_all_st
#print axioms hd_all_mu_st
#print axioms hd_all_seed_st
#print axioms hd_all_retry_st
#print axioms hintEv_st
