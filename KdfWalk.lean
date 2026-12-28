/-
`hd_kdf` and `walk_count` in one inequality.

`walk_runs` counts `walk_count` over the hash, the account and the coins as well as the seeds:
the runs of `runC` that do not end with `InvC` are at most (2n + 1)·mk·n/|S| of all runs, mk
being the number of seeds that give one node key under one parent. `hd_kdf_walk`: the chance
that the adversary forges or the run does not end with `InvC` is at most the bound of `hd_kdf`
plus (2n + 1)·mk·n/|S|.
-/
import Kdf
import Final

open Finset Classical

noncomputable section

section runs
variable {R L M W Msg MsgB Rho Ch S Ω' Kx ι : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Fintype S]
  [Fintype Ω'] [Fintype M] [Fintype MsgB] [Fintype W] [Fintype Ch]

/-- `walk_count` over the hash and ω' as well as the seeds. -/
theorem walk_runs (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (t : Ω' → M) (s : Ω' → L)
    (pk : Ω' → Rho → M) (s' : Ω' → Rho → L) (step : Rho → Rho → Rho)
    (un : Rho → Rho → Rho) (hun : ∀ a b, un a (step a b) = b) (nk : Ω' → Rho → Kx)
    (lvl : Rho → ℕ) (D : ℕ) (hD : lvl ρ0 < D) (cs : Ω' → ℕ → L × M) (n mk : ℕ) (x0 : S)
    (a : Ω' → AdvC (M × MsgB × W) Ch Kx ι Rho (R × L × W) Msg)
    (hmk : ∀ ω par v, (Finset.univ.filter fun y : S => nk ω (step par (g y)) = v).card ≤ mk)
    (hfit : ∀ ω, (a ω).paths n) :
    countRuns (fun x : (M × MsgB × W → Ch) × (Ω' × (Fin n → S)) =>
        ¬ ∃ V', InvC (sysS g ch A p rt rnd enc (t x.2.1) (s x.2.1) ρ0 (pk x.2.1) (s' x.2.1)
            step (okD lvl D ρ0) (cs x.2.1) n x.2.2) (nk x.2.1) lvl D ρ0
          (tabC (sysS g ch A p rt rnd enc (t x.2.1) (s x.2.1) ρ0 (pk x.2.1) (s' x.2.1)
            step (okD lvl D ρ0) (cs x.2.1) n x.2.2) x.1 (nk x.2.1) lvl D ρ0 (a x.2.1)
            (fun _ => none) [] 0)
          (runC (sysS g ch A p rt rnd enc (t x.2.1) (s x.2.1) ρ0 (pk x.2.1) (s' x.2.1)
            step (okD lvl D ρ0) (cs x.2.1) n x.2.2) x.1 (nk x.2.1) lvl D ρ0 (a x.2.1)
            (fun _ => none) [] 0 []).2.1 V')
        * Fintype.card S
      ≤ Fintype.card ((M × MsgB × W → Ch) × Ω')
        * ((n + n + 1) * mk * n * Fintype.card S ^ n) := by
  have h := fib_count (Q := M × MsgB × W) (C := Ch) (Ω' := Ω') (T := Fin n → S)
    (fun x : (M × MsgB × W → Ch) × (Ω' × (Fin n → S)) =>
        ¬ ∃ V', InvC (sysS g ch A p rt rnd enc (t x.2.1) (s x.2.1) ρ0 (pk x.2.1) (s' x.2.1)
            step (okD lvl D ρ0) (cs x.2.1) n x.2.2) (nk x.2.1) lvl D ρ0
          (tabC (sysS g ch A p rt rnd enc (t x.2.1) (s x.2.1) ρ0 (pk x.2.1) (s' x.2.1)
            step (okD lvl D ρ0) (cs x.2.1) n x.2.2) x.1 (nk x.2.1) lvl D ρ0 (a x.2.1)
            (fun _ => none) [] 0)
          (runC (sysS g ch A p rt rnd enc (t x.2.1) (s x.2.1) ρ0 (pk x.2.1) (s' x.2.1)
            step (okD lvl D ρ0) (cs x.2.1) n x.2.2) x.1 (nk x.2.1) lvl D ρ0 (a x.2.1)
            (fun _ => none) [] 0 []).2.1 V')
    ((n + n + 1) * mk * n * Fintype.card S ^ n) (Fintype.card S) fun G ω => by
    have w := walk_count g n (sysS g ch A p rt rnd enc (t ω) (s ω) ρ0 (pk ω) (s' ω) step
        (okD lvl D ρ0) (cs ω) n) step (cs ω) G
      (fun ρ μ c => sign (ch ∘ G) A p rt rnd (pk ω ρ) (s ω + s' ω ρ) (enc μ none) c.1 c.2)
      un (nk ω) lvl D ρ0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun f i hi => by simp [sysS, schemeSys, str, hi]) (fun _ => rfl) hD hun mk (hmk ω) x0
      (a ω) (hfit ω)
    convert w using 3
    ext f
    simp only [mem_filter, mem_univ, true_and]
  rw [countRuns_eq] at h
  convert h using 3

end runs

section join
variable {Q C Ω' T : Type} [Fintype Q] [Fintype C] [Fintype Ω'] [Fintype T]

/-- A bound on the chance of P1 and a count of P2 by fibres bound the chance of P1 or P2. -/
theorem or_walk (P1 P2 : (Q → C) × (Ω' × T) → Prop) (K c Tc : ℕ) (hc : 0 < c)
    (hT : Fintype.card T = Tc)
    (h2 : countRuns P2 * c ≤ Fintype.card ((Q → C) × Ω') * (K * Tc)) (ε : ℝ)
    (h1 : (countRuns P1 : ℝ) / allRuns Q C (Ω' × T) ≤ ε) :
    (countRuns (fun p => P1 p ∨ P2 p) : ℝ) / allRuns Q C (Ω' × T) ≤ ε + (K : ℝ) / c := by
  have hor := countRuns_or P1 P2
  rw [allRuns_prod, hT] at h1 ⊢
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hor' : (countRuns (fun p => P1 p ∨ P2 p) : ℝ) ≤ countRuns P1 + countRuns P2 := by
    exact_mod_cast hor
  have h2' : (countRuns P2 : ℝ) * c ≤ Fintype.card ((Q → C) × Ω') * (K * Tc) := by
    exact_mod_cast h2
  rcases Nat.eq_zero_or_pos (Fintype.card ((Q → C) × Ω') * Tc) with h0 | h0
  · have e : ((Fintype.card ((Q → C) × Ω') * Tc : ℕ) : ℝ) = 0 := by exact_mod_cast h0
    simp only [e, div_zero] at h1 ⊢
    have : (0 : ℝ) ≤ (K : ℝ) / c := by positivity
    linarith
  · have hA : (0 : ℝ) < ((Fintype.card ((Q → C) × Ω') * Tc : ℕ) : ℝ) := by exact_mod_cast h0
    have h3 : (countRuns P2 : ℝ) / ((Fintype.card ((Q → C) × Ω') * Tc : ℕ) : ℝ)
        ≤ (K : ℝ) / c := by
      rw [div_le_div_iff₀ hA hcR]
      push_cast
      nlinarith [h2']
    calc (countRuns (fun p => P1 p ∨ P2 p) : ℝ) / ((Fintype.card ((Q → C) × Ω') * Tc : ℕ) : ℝ)
        ≤ ((countRuns P1 : ℝ) + countRuns P2) / ((Fintype.card ((Q → C) × Ω') * Tc : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hor' hA.le
      _ = (countRuns P1 : ℝ) / ((Fintype.card ((Q → C) × Ω') * Tc : ℕ) : ℝ)
          + (countRuns P2 : ℝ) / ((Fintype.card ((Q → C) × Ω') * Tc : ℕ) : ℝ) := add_div _ _ _
      _ ≤ ε + (K : ℝ) / c := add_le_add h1 h3

end join

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin Kx ι : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

open Polynomial in
/-- `hd_kdf` and `walk_count` together: the adversary forges or the run does not end with
`InvC`. -/
theorem hd_kdf_walk (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (n ns qh m mc mk : ℕ) (x0 : S)
    (aC : MV q (Fin k × Fin N) → AdvC (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch Kx ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmk : ∀ ω par v, (Finset.univ.filter fun y : S =>
      nk (t ω) (step par (g y)) = v).card ≤ mk)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hfit : ∀ key, (aC key).paths n) (hq : ∀ key, (aC key).asks qh)
    (hs : ∀ key, (aC key).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch) :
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
            (aC (t p.2.1.1)) (fun _ => none) [] 0 [])
        ∨ ¬ ∃ V', InvC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step (okD lvl D ρ0)
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) (nk (t p.2.1.1)) lvl D ρ0
          (tabC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step (okD lvl D ρ0)
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (nk (t p.2.1.1)) lvl D ρ0
            (aC (t p.2.1.1)) (fun _ => none) [] 0)
          (runC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step (okD lvl D ρ0)
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (nk (t p.2.1.1)) lvl D ρ0
            (aC (t p.2.1.1)) (fun _ => none) [] 0 []).2.1 V') : ℝ)
        / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns →
              Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              ((B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              + (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
              y.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key =>
                flatC un (nk key) lvl D ρ0 (aC key) (fun _ => none) []) (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin
                (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin
            N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key =>
                flatC un (nk key) lvl D ρ0 (aC key) (fun _ => none) []) (t y.1.2.1.1) ((y.1.1,
                y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) →
              Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin
              N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))))
              × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key =>
                flatC un (nk key) lvl D ρ0 (aC key) (fun _ => none) []) y.1.2.1 ((y.1.1, y.1.2.2),
                y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) →
              Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns →
              Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S
        + (((n + n + 1) * mk * n : ℕ) : ℝ) / Fintype.card S := by
  have h := hd_kdf (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP
    step lvl D un hun hD nk hbs hbe hsP heP hs0 he0 hlvl γ c0 n ns qh m mc x0 aC hgood hpk0 hm
    hmc hfit hq hs e0 ht w0 hinj
  have hw := walk_runs (Ω' := Ω0 × (Fin ns → Coin)) g ch A (C (Pt : ZMod q)) (rtV q Pt midt)
    (rndV q Pw midw) enc ρ0 (fun ω => t ω.1) (fun ω => sk ω.1)
    (fun ω => pkU A sP eP (t ω.1)) (fun _ => sP) step un hun (fun ω => nk (t ω.1)) lvl D hD
    (fun ω i => γ (str c0 ns ω.2 i)) n mk x0 (fun ω => aC (t ω.1)) (fun ω => hmk ω.1)
    (fun ω => hfit _)
  refine or_walk _ _ ((n + n + 1) * mk * n) (Fintype.card S) (Fintype.card S ^ n)
    Fintype.card_pos (by simp) ?_ _ h
  convert hw using 3

end final

end

#print axioms walk_runs
#print axioms hd_kdf_walk
