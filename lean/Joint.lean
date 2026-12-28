/-
`hd_ckd_loop`, `hd_kdf_walk` and `hd_kdf_hard` in one inequality.

The game is `runC` against `AdvH`. The account's material is the hardened hash at the points of
a uniform secret κ, a signature's masks are γ' of P pairs, and a pair is the sampler's output
on the first of R uniform attempts on the box that lies in the punctured disc. `hd_all`: the
chance that the adversary forges or the run does not end with `InvC` is at most the bound of
`hd_kdf` with masks drawn from the ideal weights, against the adversary with one fixed table
answering its hardened queries, plus ns·P·(1/4)^R, qH/|K| and (2n + 1)·mk·n/|S|.
-/
import CkdLoop
import KdfWalk
import KdfHard
import KdfDraw
import MuRnd
import Seed
import RetryPr

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

section real
variable {Qh Ch' Q C Cn Sd K ιh : Type} [Fintype Qh] [Fintype Ch'] [Nonempty Ch'] [Fintype Q]
  [Fintype C] [Nonempty C] [Fintype Cn] [Nonempty Cn] [Fintype Sd] [Nonempty Sd] [Fintype K]
  [Nonempty K] [Fintype ιh]

/-- A bound on the seeds for every hash, coin and κ is a bound on the chance. -/
theorem hardPr_fib (W : (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop)
    (xs : K → ιh → Qh) (c Bn : ℕ) (hc : 0 < c)
    (h : ∀ Gh G cn κ, (univ.filter fun sd : Sd => W Gh G cn sd fun i => Gh (xs κ i)).card * c
      ≤ Bn * Fintype.card Sd) :
    hardPr W xs ≤ (Bn : ℝ) / c := by
  unfold hardPr
  rw [Fintype.card_subtype]
  set s := (univ : Finset ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K))).filter fun p =>
    W p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 fun i => p.1 (xs p.2.2 i) with hs
  let f : (Qh → Ch') × (((Q → C) × (Cn × Sd)) × K) → (Qh → Ch') × (Q → C) × Cn × K :=
    fun p => (p.1, p.2.1.1, p.2.1.2.1, p.2.2)
  have hsum := card_eq_sum_card_fiberwise (s := s) (t := univ) (f := f) fun _ _ => mem_univ _
  have hfib : ∀ b : (Qh → Ch') × (Q → C) × Cn × K,
      (s.filter fun p => f p = b).card * c ≤ Bn * Fintype.card Sd := by
    intro b
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn (fun p => p.2.1.2.2) ?_ ?_))
      (h b.1 b.2.1 b.2.2.1 b.2.2.2)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      have hw := (mem_filter.mp hp1).2
      rw [← hp2]
      exact mem_filter.mpr ⟨mem_univ _, hw⟩
    · intro p hp p' hp' e
      have e1 : f p = f p' := ((mem_filter.mp hp).2).trans ((mem_filter.mp hp').2).symm
      simp only [f, Prod.mk.injEq] at e1
      obtain ⟨a1, a2, a3, a4⟩ := e1
      exact Prod.ext a1 (Prod.ext (Prod.ext a2 (Prod.ext a3 e)) a4)
  have hmul : s.card * c
      ≤ Fintype.card ((Qh → Ch') × (Q → C) × Cn × K) * (Bn * Fintype.card Sd) := by
    rw [hsum, sum_mul]
    refine le_trans (sum_le_sum fun b _ => hfib b) ?_
    rw [sum_const, card_univ, smul_eq_mul]
  have hcard : Fintype.card ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K))
      = Fintype.card ((Qh → Ch') × (Q → C) × Cn × K) * Fintype.card Sd := by
    simp only [Fintype.card_prod]
    ring
  rw [hcard]
  have hB : (0 : ℝ) < Fintype.card ((Qh → Ch') × (Q → C) × Cn × K) := by
    exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < Fintype.card Sd := by exact_mod_cast Fintype.card_pos
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  push_cast
  rw [div_le_div_iff₀ (mul_pos hB hS) hcR]
  have hm : (s.card : ℝ) * c
      ≤ Fintype.card ((Qh → Ch') × (Q → C) × Cn × K) * ((Bn : ℝ) * Fintype.card Sd) := by
    exact_mod_cast hmul
  linarith

end real

section walk
variable {R L M W Msg MsgB Rho Ch S Kx ι : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Fintype S]

/-- `walk_count` for the scheme's system, with the hash and everything but the seeds fixed. -/
theorem walk_fib (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (t : M) (s : L)
    (pk : Rho → M) (s' : Rho → L) (step : Rho → Rho → Rho)
    (un : Rho → Rho → Rho) (hun : ∀ a b, un a (step a b) = b) (nk : Rho → Kx)
    (lvl : Rho → ℕ) (D : ℕ) (hD : lvl ρ0 < D) (cs : ℕ → L × M) (n mk : ℕ) (x0 : S)
    (G : M × MsgB × W → Ch)
    (a : AdvC (M × MsgB × W) Ch Kx ι Rho (R × L × W) Msg)
    (hmk : ∀ par v, (Finset.univ.filter fun y : S => nk (step par (g y)) = v).card ≤ mk)
    (hfit : a.paths n) :
    (univ.filter fun sd : Fin n → S =>
        ¬ ∃ V', InvC (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n sd) nk lvl D
            ρ0
          (tabC (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n sd) G nk lvl D ρ0
            a (fun _ => none) [] 0)
          (runC (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n sd) G nk lvl D ρ0
            a (fun _ => none) [] 0 []).2.1 V').card
        * Fintype.card S
      ≤ (n + n + 1) * mk * n * Fintype.card S ^ n := by
  have w := walk_count g n (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n)
    step cs G (fun ρ μ c => sign (ch ∘ G) A p rt rnd (pk ρ) (s + s' ρ) (enc μ none) c.1 c.2)
    un nk lvl D ρ0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f i hi => by simp [sysS, schemeSys, str, hi]) (fun _ => rfl) hD hun mk hmk x0 a hfit
  convert w using 3

end walk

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
/-- The game by node key with a hardened account, the sampler on the grid and its redraw
loop: forgery or a run that does not end with `InvC`. -/
theorem hd_all (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch) :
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
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ) * sharp (mixQ
          (boxI M) (Qid σ2) (fun (x : ((MV q (Fin k × Fin N) × ((ιh → Ch') × (Fin n → S))) × (Fin
          (qh + ns + 1) → Ch)) × Ch) (v : Fin ns × Fin P → ℤ × ℤ) => msisSol A (pairSemi (q' := q)
          (1 : ℝ) zero_le_one) ((B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) +
          midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) + (B + τ * (D * bs) + τ * (D * be) + (τ *
          (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))) x.1.1.1 (extU2 ch
          A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 :
          ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2
          * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP)
          (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0 (fun key => flatC un (nk key) lvl D ρ0
          (rsv Gh0 (aH key)) (fun _ => none) []) (qh + ns + 1) (((x.1.1.1, (x.1.1.2, fun s j => v
          (s, j))), x.1.2), x.2))))) + (mixQ (boxI M) (Qid σ2) (fun (x : (((MV q
          (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((ιh → Ch') ×
          (Fin n → S))) × (Fin ns → Ch)) (v : Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C (Pt : ZMod
          q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one)
          (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ))
          * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ'
          (fun j => out (c0 j).1) n ns w0 (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key))
          (fun _ => none) []) (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))), x.2)) - mixQ
          (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N)
          ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((ιh → Ch') × (Fin n → S)))) × (Fin ns → Ch))
          (v : Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw
          midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D *
          be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g
          step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0
          (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) x.1.2.1
          ((x.1.1, (x.1.2.2, fun s j => v (s, j))), x.2)) + 2 * (1 / 2 : ℝ) ^ 74) + ((ns * ns + (qh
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
  have hKd := hd_kdf (τ := τ) (Coin := Fin P → Pts hG NG) g ch hch A B bs be hPt hmidt hqt hPw
    hmidw hqw enc henc ρ0 t sk sP eP step lvl D un hun hD nk hbs hbe hsP heP hs0 he0 hlvl
    (γ' ∘ fun (c : Fin P → Pts hG NG) j => (fun ω : Pts hG NG => out ω.1) (c j)) c0 n ns qh m
    ⌊(sharp μ) * Fintype.card (Fin P → Pts hG NG)⌋₊ x0
    (fun key => rsv Gh0 (aH key)) hgood hpk0 hm
    (draw_mc A (fun ω : Pts hG NG => out ω.1) (boxI M) hT (Qid σ2) hQ hQ1 hxx γ' hkP μ hμ0
      (hμ M))
    (hfit Gh0) (hq Gh0) (hs Gh0) e0 ht w0 hinj
  have hDr := rhs_draw g ch A (fun ω : Pts hG NG => out ω.1) (boxI M) hT (Qid σ2) hQ hQ1 hxx γ'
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
/-- `hd_all` with a mask laid out in pairs: the pairs of Ja give the first part, each pair of
Jb gives two coefficients of the second, and μ is `rhoMu` to the size of Jb. -/
theorem hd_all_mu (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch)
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
        G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0 []).2.1 V') xs ≤ ((qh + ns
        + 1 : ℕ) : ℝ) / Fintype.card Ch + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ) * sharp (mixQ (boxI M)
          (Qid
        σ2) (fun (x : ((MV q (Fin k × Fin N) × ((ιh → Ch') × (Fin n → S))) × (Fin (qh + ns + 1) →
        Ch)) × Ch) (v : Fin ns × Fin P → ℤ × ℤ) => msisSol A (pairSemi (q' := q) (1 : ℝ)
        zero_le_one) ((B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q
        % Pw : ℕ)) * Real.sqrt (k * N)) + (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt :
        ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))) x.1.1.1 (extU2 ch A (C (Pt : ZMod q))
        (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ
        * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) *
        Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j
        => out (c0 j).1) n ns w0 (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _
        => none) []) (qh + ns + 1) (((x.1.1.1, (x.1.1.2, fun s j => v (s, j))), x.1.2), x.2))))) +
          (mixQ (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q
        / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((ιh → Ch') × (Fin n → S))) × (Fin ns → Ch)) (v :
        Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
        (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ *
        (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD
        lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0 (fun key =>
        flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) (t x.1.2.1) ((x.1.1,
        (x.1.2, fun s j => v (s, j))), x.2)) - mixQ (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k ×
        Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((ιh
        → Ch') × (Fin n → S)))) × (Fin ns → Ch)) (v : Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C
        (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ)
        zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q
        % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ =>
        eP) γ' (fun j => out (c0 j).1) n ns w0 (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH
        key)) (fun _ => none) []) x.1.2.1 ((x.1.1, (x.1.2.2, fun s j => v (s, j))), x.2)) + 2 * (1
        / 2 : ℝ) ^ 74) + ((ns * ns + (qh + 1) * ns : ℕ) : ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card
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
  exact hd_all g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP step lvl D un
      hun hD nk hbs hbe hsP heP hs0 he0 hlvl hh hNe hNG hσ hσ41 hδ0 hδ hlo hhi γ' c0 c0L hc0 d n ns
      qh m mk x0 hkP hk (rhoMu Pw H σ2 ^ Fintype.card Jb) (pow_nonneg (rhoMu_nonneg Pw H hσ0) _) aH
      hgood hpk0 hm hmk hmu hfit hq hs qH hqH xs hx hpt e0 ht w0 hinj

open Polynomial in
/-- `hd_all_mu` when a seed is the sampler's inputs for the tweak: the seed gives the draws
of Ta ⊕ Tb with at most cS seeds on one, the pairs of Ta give the first part of the tweak
and each pair of Tb gives two coefficients of the second. m is `mSeed` and mk bounds the
seeds with one value of a part cc of the seed that the node key gives. -/
theorem hd_all_seed (g : S → Rho)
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
    (hinj : Function.Injective ch)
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
        G (nk (t ys)) lvl D ρ0 (rsv Gh (aH (t ys))) (fun _ => none) [] 0 []).2.1 V') xs ≤ ((qh + ns
        + 1 : ℕ) : ℝ) / Fintype.card Ch + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ) * sharp (mixQ (boxI M)
          (Qid
        σ2) (fun (x : ((MV q (Fin k × Fin N) × ((ιh → Ch') × (Fin n → S))) × (Fin (qh + ns + 1) →
        Ch)) × Ch) (v : Fin ns × Fin P → ℤ × ℤ) => msisSol A (pairSemi (q' := q) (1 : ℝ)
        zero_le_one) ((B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q
        % Pw : ℕ)) * Real.sqrt (k * N)) + (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt :
        ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))) x.1.1.1 (extU2 ch A (C (Pt : ZMod q))
        (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ
        * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) *
        Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j
        => out (c0 j).1) n ns w0 (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _
        => none) []) (qh + ns + 1) (((x.1.1.1, (x.1.1.2, fun s j => v (s, j))), x.1.2), x.2))))) +
          (mixQ (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q
        / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((ιh → Ch') × (Fin n → S))) × (Fin ns → Ch)) (v :
        Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
        (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ *
        (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD
        lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0 (fun key =>
        flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) (t x.1.2.1) ((x.1.1,
        (x.1.2, fun s j => v (s, j))), x.2)) - mixQ (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k ×
        Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((ιh
        → Ch') × (Fin n → S)))) × (Fin ns → Ch)) (v : Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C
        (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ)
        zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q
        % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ =>
        eP) γ' (fun j => out (c0 j).1) n ns w0 (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH
        key)) (fun _ => none) []) x.1.2.1 ((x.1.1, (x.1.2.2, fun s j => v (s, j))), x.2)) + 2 * (1
        / 2 : ℝ) ^ 74) + ((ns * ns + (qh + 1) * ns : ℕ) : ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card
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
  exact hd_all_mu g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP step lvl D
      un hun hD nk hbs hbe hsP heP hs0 he0 hlvl hh hNe hNG hσ hσ41 hδ0 hδ hlo hhi γ' c0 c0L hc0 d n
      ns qh (mSeed cS (Fintype.card (Pts hG NG)) (Fintype.card Ta + Fintype.card Tb) (Fintype.card
      Tb) (Real.sqrt ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey H σt2))) mk x0 hkP hk aH hgood hpk0 hm (fun
      ω par v => hmk_cc nk g step cc fk hfk mk hcc (t ω) par v) hfit hq hs qH hqH xs hx hpt e0 ht
      w0 hinj e Rm Em i1 i2 hE1 hE2 hγ H hH

open Polynomial in
/-- `hd_all_seed` for a signer that checks a signature with `acc` and has Rr more attempts,
whose coins are any function `ex` of the first attempts' draws and of other randomness E.
The term added is ns times the fraction pc of first draws whose signature fails `acc`. -/
theorem hd_all_retry (g : S → Rho)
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
    (hinj : Function.Injective ch)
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
        xs ≤ ((qh + ns + 1 : ℕ) : ℝ) /
        Fintype.card Ch + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ) * sharp (mixQ (boxI M) (Qid σ2) (fun
          (x :
        ((MV q (Fin k × Fin N) × ((ιh → Ch') × (Fin n → S))) × (Fin (qh + ns + 1) → Ch)) × Ch) (v :
        Fin ns × Fin P → ℤ × ℤ) => msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one) ((B + τ * (D
        * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k
        * N)) + (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw
        : ℕ)) * Real.sqrt (k * N))) x.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q
        Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D *
        be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g
        step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0
        (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) (qh + ns + 1)
        (((x.1.1.1, (x.1.1.2, fun s j => v (s, j))), x.1.2), x.2))))) + (mixQ
        (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕
        Fin ns) → Ch) × ((ιh → Ch') × (Fin n → S))) × (Fin ns → Ch)) (v : Fin ns × Fin P → ℤ × ℤ)
        => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q'
        := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) +
        midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ =>
        sP) (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0 (fun key => flatC un (nk key) lvl D ρ0
        (rsv Gh0 (aH key)) (fun _ => none) []) (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))),
        x.2)) - mixQ (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin
        k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((ιh → Ch') × (Fin n → S)))) × (Fin ns
        → Ch)) (v : Fin ns × Fin P → ℤ × ℤ) => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV
        q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D *
        be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g
        step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j => out (c0 j).1) n ns w0
        (fun key => flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) x.1.2.1
        ((x.1.1, (x.1.2.2, fun s j => v (s, j))), x.2)) + 2 * (1 / 2 : ℝ) ^ 74) + ((ns * ns + (qh +
        1) * ns : ℕ) : ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card Jb)) + ((qh * ns : ℕ)
        : ℝ) * (sharp (rhoMu Pw H σ2 ^ Fintype.card Jb)) + ((((qh + n + 1) * (mSeed cS
        (Fintype.card (Pts hG NG)) (Fintype.card Ta + Fintype.card Tb) (Fintype.card Tb) (Real.sqrt
        ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey H σt2))) * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * (mSeed cS
        (Fintype.card (Pts hG NG)) (Fintype.card Ta + Fintype.card Tb) (Fintype.card Tb) (Real.sqrt
        ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey H σt2))) * n : ℕ) : ℝ)) / Fintype.card S + ((ns * P : ℕ)
        : ℝ) * (1 / 4 : ℝ) ^ R + (qH : ℝ) / Fintype.card K + (((n + n + 1) * mk * n : ℕ) : ℝ) /
        Fintype.card S + ((pc * ns : ℕ) : ℝ) / Fintype.card (Fin P → Fin R → Box NG) := by
  obtain ⟨Gh0, M, hT, h⟩ := hd_all_seed g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0
      t sk
      sP eP step lvl D un hun hD nk hbs hbe hsP heP hs0 he0 hlvl hh hNe hNG hσ hσ41 hδ0 hδ hlo hhi
      γ' c0 c0L hc0 d n ns qh mk x0 hkP hk aH hgood hpk0 hfit hq hs qH hqH xs hx hpt e0 ht w0 hinj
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

end

#print axioms hd_all
#print axioms hd_all_mu
#print axioms hd_all_seed
#print axioms hd_all_retry
