/-
The extractor with two runs of the adversary.

`extG` of Asm.lean tries every query index, which is Q + 1 runs. `ext2` reads the index off the
first run, as the place where that run asked its own output's hash point, and runs once more
with that query answered by the new challenge. `ext2_sol`: for an algorithm that asks no point
at two places, the forking event makes its output an MSIS solution. `hd_final2` is `hd_final`
with `extU2`, which is `ext2` for the reduction `uniB`.
-/
import Asm

open Finset Classical

set_option linter.unusedSectionVars false

section msis
variable {C R L M W Ω Qx Oe : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [Inhabited C] {q : ℕ}

/-- The place among the first run's queries of the hash point of its output. -/
noncomputable def forkIdx (pt : Ω → Oe → Qx) (a : Ω → HA Qx C Oe) (x : Ω × (Fin q → C)) :
    Option (Fin q) :=
  if h : ∃ i : Fin q, (a x.1).query (strm x.2) i = some (pt x.1 ((a x.1).out (strm x.2)))
  then some (Classical.choose h) else none

/-- Two runs: the first fixes the index and the second answers that query with y.2. -/
noncomputable def ext2 (pt : Ω → Oe → Qx) (sol : Ω → Oe → W × L × M) (a : Ω → HA Qx C Oe)
    (ch : C → R) (y : (Ω × (Fin q → C)) × C) : R × L × M :=
  match forkIdx pt a y.1 with
  | some i => forkOut sol a ch y i
  | none => 0

theorem ext2_sol (pt : Ω → Oe → Qx) (sol : Ω → Oe → W × L × M) (a : Ω → HA Qx C Oe)
    (t : Ω → M) (ch : C → R) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (y : (Ω × (Fin q → C)) × C)
    (huniq : ∀ ω (h : ℕ → C) (i j : ℕ) (x : Qx),
      (a ω).query h i = some x → (a ω).query h j = some x → i = j)
    (h : ∃ i : Fin q, winsG pt sol a t ch A up Nm B i y.1
      ∧ forkSolG sol a t ch A Nm B i y.1 (y.1.1, Function.update y.1.2 i y.2)) :
    msisSol A Nm (B + B) (t y.1.1) (ext2 pt sol a ch y) := by
  obtain ⟨i, hw, hi⟩ := h
  have hex : ∃ i : Fin q,
      (a y.1.1).query (strm y.1.2) i = some (pt y.1.1 ((a y.1.1).out (strm y.1.2))) := ⟨i, hw.1⟩
  have hc : Classical.choose hex = i :=
    Fin.ext (huniq _ _ _ _ _ (Classical.choose_spec hex) hw.1)
  have hidx : forkIdx pt a y.1 = some i := by
    unfold forkIdx
    rw [dif_pos hex, hc]
  unfold ext2
  rw [hidx]
  exact forkSolG_out sol a t ch A Nm B i y hi

end msis

section ev
variable {R L M W Msg MsgB Rho Ch Coin Ω0 S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- `ext2` for the reduction `uniB`, as a function of the uniform key and the randomness. -/
noncomputable def extU2 (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) [Inhabited Ch]
    (Qn : ℕ) (y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin Qn → Ch)) × Ch) : R × L × M :=
  ext2 (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (ptH ns (fkT enc ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1)) (fwT A p rt rnd (pkU A (s'
          ω.2.1.1) (e' ω.2.1.1) ω.1)) oc.1,
          fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1))
    (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1,
          fzT A p rt rnd up ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1) oc.1))
    (uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a) ch y

theorem forkExt_sol2 (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) [Inhabited Ch]
    (Qn : ℕ) (y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin Qn → Ch)) × Ch)
    (h : forkExt ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a Qn y) :
    msisSol A Nm (Br + Br) y.1.1.1 (extU2 ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a Qn y) := by
  unfold forkExt at h
  unfold extU2
  refine ext2_sol _ _ _ (fun ω => ω.1) ch A up Nm Br y ?_ h
  intro ω hh i j x hi hj
  unfold uniB bHΩ at hi hj
  exact bH_uniq _ _ _ _ _ _ _ _ _ hh i j x hi hj

end ev

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

open Polynomial in
/-- `hd_final` with the two-run extractor `extU2` in place of `extU`. -/
theorem hd_final2 (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch) :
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
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              ((B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              + (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
              y.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
          / Fintype.card S
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  have h := hd_le_hmlwe (τ := τ) g ch hch A B (D * bs) (D * be) hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk (fun _ => sP) (fun _ => eP) step ok γ c0 n ns qh m mc x0 a hpk0 hm hmc (fun _ => by rw [hs0, he0, norm_zero, norm_zero]; exact ⟨mul_nonneg (Nat.cast_nonneg _) hbs, mul_nonneg (Nat.cast_nonneg _) hbe⟩) hfit hq hs e0 ht w0 hinj
  have hF : ((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              forkExt ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (qh + ns + 1) y).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)
      ≤ ((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              ((B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              + (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
              y.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch) := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.monotone_filter_right _ fun y _ hy => forkExt_sol2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy))) (by positivity)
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
  have hs2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (qh + ns + 1)))
  linarith [h, hs2, hT]

end final

#print axioms ext2_sol
#print axioms hd_final2
