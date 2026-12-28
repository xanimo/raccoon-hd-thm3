/-
The hd game against the hint-form programmed game, in one inequality.

`hintEv` is the event of the hint-form game: the forgery is fresh, its challenge is the
oracle's at the point `ptH` gives from the table of issued commitments, and the vector is
short. `toSA_base`: every message the base signer saw is an encoding of a message the
adversary asked, so a fresh forgery is fresh for the base signer.
`hd_le_hint` multiplies `hd_le_prog`, `prog_le_runT` and `hintRun_real`, for t = A sk + e0:
  Pr[hd game won] ≤ Pr[hintEv in hintRun at the real key]
      + (ns + q_h + 1)·ns·mc/|Coin| + q_h·ns·mc/|Coin|
      + Pr[a handle the reduction issued is large] + 3·(q_h + n + 1)·m·n/|S|
-/
import Tab

open Polynomial Classical

theorem hop_arith (PROG HINT c CN S1 D : ℕ) (h2 : PROG * c ≤ HINT * c + D) :
    PROG * (c * CN) * S1 ≤ HINT * (c * CN) * S1 + D * CN * S1 :=
  calc PROG * (c * CN) * S1 = PROG * c * (CN * S1) := by ring
    _ ≤ (HINT * c + D) * (CN * S1) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

section ev
variable {R L M W Msg MsgB Rho Ch Out Coin Kq Sg : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The forgery's key, commitment and vector, from the end of a run. -/
def fkT (enc : Msg → Option M → MsgB) (t : M) (pk : Rho → M)
    (r : (((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB) × (ℕ → W)) : M
      × MsgB
      :=
  (t, enc r.1.1.1.1 (some (pk r.1.1.1.2.1)))

def fwT (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (pk : Rho → M)
    (r : (((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB) × (ℕ → W)) : W
      :=
  commit A p rt rnd (pk r.1.1.1.2.1) r.1.1.1.2.2

def fzT (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M) (t : M) (pk : Rho → M)
    (s' : Rho → L)
    (r : (((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB) × (ℕ → W)) : L
      × M :=
  (r.1.1.1.2.2.2.1 - r.1.1.1.2.2.1 • s' r.1.1.1.2.1,
    up (fwT A p rt rnd pk r)
      - (A (r.1.1.1.2.2.2.1 - r.1.1.1.2.2.1 • s' r.1.1.1.2.1) - r.1.1.1.2.2.1 • t))

theorem fzT_sol (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M) (t : M)
    (pk : Rho → M) (s' : Rho → L)
    (r : (((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB) × (ℕ → W)) :
    A (fzT A p rt rnd up t pk s' r).1 + (fzT A p rt rnd up t pk s' r).2
      - r.1.1.1.2.2.1 • t = up (fwT A p rt rnd pk r) := by
  simp only [fzT]; abel

/-- A fresh forgery with a short vector whose challenge is the oracle's at pt. -/
def shortPt (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (t : M) (pk : Rho → M)
    (s' : Rho → L) {N : ℕ} (H : (M × MsgB) × (W ⊕ Fin N) → Ch)
    (o : ((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB)
    (pt : (M × MsgB) × (W ⊕ Fin N)) : Prop :=
  (∀ m ∈ o.1.2.2, enc o.1.1.1 (some (pk o.1.1.2.1)) ≠ enc m.1 (some (pk m.2))) ∧
    o.1.1.2.2.1 = ch (H pt) ∧
    Nm (o.1.1.2.2.2.1 - o.1.1.2.2.1 • s' o.1.1.2.1,
      up (commit A p rt rnd (pk o.1.1.2.1) o.1.1.2.2)
        - (A (o.1.1.2.2.2.1 - o.1.1.2.2.1 • s' o.1.1.2.1) - o.1.1.2.2.1 • t)) ≤ Br

/-- The event of the hint-form game: `shortPt` at the point the table of issued commitments
gives. -/
def hintEv (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (t : M) (pk : Rho → M)
    (s' : Rho → L) (N : ℕ) (H : (M × MsgB) × (W ⊕ Fin N) → Ch)
    (r : (((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB) × (ℕ → W)) :
      Prop :=
  shortPt ch A p rt rnd up Nm Br enc t pk s' H r.1 (ptH N (fkT enc t pk) (fwT A p rt rnd pk) r)

/-- Every message the base signer saw is the pair of a message the adversary asked and the key
of the handle it asked it under. -/
theorem toSA_base (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (t : M) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (ρs : ℕ → Rho)
    (key : MsgB → M × MsgB) (Wh : Coin → Ch → W) (sgh : Coin → Ch → R × L × W) (N : ℕ) (w0 : W)
    (cs : ℕ → Coin) (H : (M × MsgB) × (W ⊕ Fin N) → Ch)
    (a : Adv (M × MsgB × W) Ch Rho (R × L × W) Msg Out) (I : List Rho)
    (ML : List (Msg × Rho)) (nb : ℕ)
    (wc : ℕ → W) (Mb : List MsgB) (h0 : ∀ mb ∈ Mb, ∃ m ∈ ML, mb = enc m.1 (some (pk m.2))) :
    ∀ mb ∈ (runH key Wh sgh N w0 cs H (toSA A p rt rnd enc t ρ0 pk s' step ok ρs a I ML) nb wc
        Mb).1.2.2,
      ∃ m ∈ (runH key Wh sgh N w0 cs H (toSA A p rt rnd enc t ρ0 pk s' step ok ρs a I ML) nb wc
        Mb).1.1.2.2, mb = enc m.1 (some (pk m.2)) := by
  induction a generalizing I ML nb wc Mb with
  | done o => exact h0
  | hash x k ih =>
    simp only [toSA, runH]
    exact ih _ I ML nb wc Mb h0
  | rand par k ih =>
    simp only [toSA]
    split_ifs
    · exact ih _ _ ML nb wc Mb h0
    · exact ih _ I ML nb wc Mb h0
  | sign μ ρ k ih =>
    by_cases hi : ρ = ρ0 ∨ ρ ∈ I
    · have e : toSA A p rt rnd enc t ρ0 pk s' step ok ρs (Adv.sign μ ρ k) I ML
          = .sign (enc μ (some (pk ρ))) fun o => toSA A p rt rnd enc t ρ0 pk s' step ok ρs
            (k (o.map (conv A p rt rnd t (pk ρ) (s' ρ)))) I ((μ, ρ) :: ML) := by
        simp only [toSA]
        exact if_pos hi
      rw [e]
      simp only [runH]
      refine ih _ I ((μ, ρ) :: ML) _ _ _ fun mb hmb => ?_
      rcases List.mem_cons.mp hmb with h | h
      · exact ⟨(μ, ρ), List.mem_cons_self .., h⟩
      · obtain ⟨m, hm, e'⟩ := h0 mb h
        exact ⟨m, List.mem_cons_of_mem _ hm, e'⟩
    · have e : toSA A p rt rnd enc t ρ0 pk s' step ok ρs (Adv.sign μ ρ k) I ML
          = toSA A p rt rnd enc t ρ0 pk s' step ok ρs (k none) I ML := by
        simp only [toSA]
        exact if_neg hi
      rw [e]
      exact ih _ I ML nb wc Mb h0

end ev

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]

theorem hd_le_hint (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (hfit : ∀ ω, (a ω).fits n) (hq : ∀ ω, (a ω).asks qh) (hs : ∀ ω, (a ω).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) :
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
      ≤ (Finset.univ.filter fun p : ((MV q (Fin k × Fin N) × MsgB)
              × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch)
            × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) =>
          hintEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc (t p.2.1.1) (pk p.2.1.1) (s' p.2.1.1) ns p.1
            (hintRun ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (sk p.2.1.1) (e0 p.2.1.1) γ ns w0 (str c0 ns p.2.2)
              (t p.2.1.1) p.1
              (toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t p.2.1.1) ρ0
                (pk p.2.1.1) (s' p.2.1.1) step ok (str ρ0 n (g ∘ p.2.1.2)) (a p.2.1.1) [] []))).card
          * (Fintype.card Coin * Fintype.card (Fin ns → Coin))
          * (Fintype.card S * Fintype.card (Fin n → S))
        + (ns * mc * ns + (qh + 1) * mc * ns) * Fintype.card Coin ^ ns
          * (Fintype.card ((MV q (Fin k × Fin N) × MsgB)
              × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) * Fintype.card (Ω0 × (Fin n → S)))
          * Fintype.card (Fin ns → Coin) * (Fintype.card S * Fintype.card (Fin n → S))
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
  have h1 := hd_le_prog g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk pk s' e'
    step ok γ c0 n ns qh m mc x0 a hpk0 hm hmc hkey h0 hfit hq hs
  have h2 := prog_le_runT (Ω' := Ω0 × (Fin n → S)) (fun ω μ => (t ω.1, μ))
    (fun _ (c : Coin) => rndV q Pw midw (A (γ c).1 + (γ c).2))
    (fun ω c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t ω.1) (sk ω.1) (γ c)) ns mc qh w0 c0
    (fun ω => toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ω.1) ρ0 (pk ω.1) (s' ω.1) step ok (str ρ0 n (g ∘ ω.2)) (a ω.1) [] [])
    (fun ω o => (t ω.1, enc o.1.1 (some (pk ω.1 o.1.2.1))))
    (fun ω o => commit A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (pk ω.1 o.1.2.1) o.1.2.2)
    (fun H ω o pt => shortPt ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
      (pairSemi (q' := q) (1 : ℝ) zero_le_one)
      (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
      enc (t ω.1.1) (pk ω.1.1) (s' ω.1.1) H o pt)
    (fun _ => hmc) (fun ω => toSA_fits _ _ _ _ _ _ _ _ _ _ _ _ _ ns [] [] (hs ω.1))
    (fun ω => toSA_asks _ _ _ _ _ _ _ _ _ _ _ _ _ qh [] [] (hq ω.1))
  have hr : ∀ (ω : Ω0) (cs : ℕ → Coin) H
      (b : SA (MV q (Fin k × Fin N) × MsgB) (MV (q / Pw) (Fin k × Fin N)) Ch
        ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) MsgB
        ((Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)))
          × List Rho × List (Msg × Rho))),
      runH (fun μ => (t ω, μ)) (fun (c : Coin) (_ : Ch) => rndV q Pw midw (A (γ c).1 + (γ c).2))
          (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t ω) (sk ω) (γ c)) ns w0 cs H b 0 (fun _ => w0) []
        = hintRun ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (sk ω) (e0 ω) γ ns w0 cs (t ω) H b :=
    fun ω cs H b => (hintRun_real ch A _ _ _ (sk ω) (e0 ω) γ ns w0 cs (t ω) (ht ω) H b).symm
  simp only [hr] at h2
  simp only [countRuns, Fintype.card_subtype] at h1 ⊢
  refine le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (hop_arith _ _ _ _ _ _ ?_) _) _) _)
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card
    (t := Finset.univ.filter fun p : ((MV q (Fin k × Fin N) × MsgB)
          × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch)
        × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) =>
      shortPt ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one)
        (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
        enc (t p.2.1.1) (pk p.2.1.1) (s' p.2.1.1) p.1
        (runSimP (progSys (fun μ => (t p.2.1.1, μ))
          (fun c : Coin => rndV q Pw midw (A (γ c).1 + (γ c).2))
          (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t p.2.1.1) (sk p.2.1.1) (γ c)) ns (str c0 ns p.2.2)) p.1
        ((toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t p.2.1.1) ρ0 (pk p.2.1.1) (s' p.2.1.1) step ok (str ρ0 n (g ∘ p.2.1.2))
          (a p.2.1.1) [] []).lift ns) 0 0 [])
        ((t p.2.1.1, enc (runSimP (progSys (fun μ => (t p.2.1.1, μ))
          (fun c : Coin => rndV q Pw midw (A (γ c).1 + (γ c).2))
          (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t p.2.1.1) (sk p.2.1.1) (γ c)) ns (str c0 ns p.2.2)) p.1
        ((toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t p.2.1.1) ρ0 (pk p.2.1.1) (s' p.2.1.1) step ok (str ρ0 n (g ∘ p.2.1.2))
          (a p.2.1.1) [] []).lift ns) 0 0 []).1.1.1 (some (pk p.2.1.1 (runSimP (progSys (fun μ =>
            (t p.2.1.1, μ))
          (fun c : Coin => rndV q Pw midw (A (γ c).1 + (γ c).2))
          (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t p.2.1.1) (sk p.2.1.1) (γ c)) ns (str c0 ns p.2.2)) p.1
        ((toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t p.2.1.1) ρ0 (pk p.2.1.1) (s' p.2.1.1) step ok (str ρ0 n (g ∘ p.2.1.2))
          (a p.2.1.1) [] []).lift ns) 0 0 []).1.1.2.1))),
          swp (fun i => rndV q Pw midw (A (γ (str c0 ns p.2.2 i)).1 + (γ (str c0 ns p.2.2 i)).2))
            ns ns (.inl (commit A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (pk p.2.1.1 (runSimP (progSys (fun μ => (t p.2.1.1, μ))
          (fun c : Coin => rndV q Pw midw (A (γ c).1 + (γ c).2))
          (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t p.2.1.1) (sk p.2.1.1) (γ c)) ns (str c0 ns p.2.2)) p.1
        ((toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t p.2.1.1) ρ0 (pk p.2.1.1) (s' p.2.1.1) step ok (str ρ0 n (g ∘ p.2.1.2))
          (a p.2.1.1) [] []).lift ns) 0 0 []).1.1.2.1) (runSimP (progSys (fun μ => (t p.2.1.1, μ))
          (fun c : Coin => rndV q Pw midw (A (γ c).1 + (γ c).2))
          (fun c => baseSg ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (t p.2.1.1) (sk p.2.1.1) (γ c)) ns (str c0 ns p.2.2)) p.1
        ((toSA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t p.2.1.1) ρ0 (pk p.2.1.1) (s' p.2.1.1) step ok (str ρ0 n (g ∘ p.2.1.2))
          (a p.2.1.1) [] []).lift ns) 0 0 []).1.1.2.2)))) ?_)) ?_
  rotate_left
  · unfold hintEv fkT fwT
    convert h2
  · intro p hp
    rw [Finset.filter_congr_decidable, Finset.mem_filter] at hp
    obtain ⟨_, hf, hc, hn⟩ := hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hc, hn⟩

end final

#print axioms toSA_base
#print axioms hd_le_hint
