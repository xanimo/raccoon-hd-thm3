/-
`hd_ckd_grid` with the loop that redraws a rejected attempt.

A coin is P loops of R attempts, an attempt a uniform point of the box. A loop gives the first
attempt in the punctured disc to the sampler, and the cell d if all R are rejected.
`hd_ckd_loop`: the chance of a forgery with this signer is at most the bound of `hd_ckd_grid`
plus ns·P·(1/4)^R.
-/
import CkdGrid
import Redraw

open Finset Classical MeasureTheory

noncomputable section

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S ι : Type} [Fintype S] [Fintype Ω0]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S] {P : ℕ}

open Polynomial in
/-- `hd_ckd_grid` with every pair drawn by a loop of R attempts. -/
theorem hd_ckd_loop (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (γ' : (Fin P → ℤ × ℤ) → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Fin P → Pts hG NG)
    {R : ℕ} (c0L : Fin P → Fin R → Box NG)
    (hc0 : ∀ j, firstAcc (decG hG NG) (c0L j) = some (c0 j)) (d : ℤ × ℤ)
    (n ns qh m : ℕ) (x0 : S) (hkP : P ≤ 1152 * 2 ^ 20) (hk : ns * P ≤ 1152 * 2 ^ 20)
    (μ : ℝ) (hμ0 : 0 ≤ μ)
    (aK : MV q (Fin k × Fin N) → AdvK (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hμ : ∀ M w, ∑ g ∈ (Fintype.piFinset fun _ : Fin P => boxI M).filter
        (fun g => rndV q Pw midw (A (γ' g).1 + (γ' g).2) = w), ∏ j, Qid σ2 (g j) ≤ μ)
    (hfit : ∀ key, (aK key).paths n) (hq : ∀ key, (aK key).asks qh)
    (hs : ∀ key, (aK key).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch) :
    ∃ M : ℕ, (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → (Fin P → Fin R → Box NG))) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List Msg =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ o.1.1 ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A sP eP (t p.2.1.1) o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runK (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step (okD lvl D ρ0)
            (fun i => (γ' ∘ fun c j => outL hG NG out d (c j)) (str c0L ns p.2.1.2 i)) n p.2.2) p.1
              lvl D ρ0
                (aK (t p.2.1.1))
            (fun _ => none) [] 0 [])) : ℝ)
        / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → (Fin P → Fin R → Box NG))) × (Fin n → S))
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (mixQ (boxI M) (Qid σ2) (fun (x : ((MV q (Fin k × Fin N) × (Ω0 × (Fin n → S))) × (Fin
              (qh + ns + 1) → Ch)) × Ch)
            (v : Fin ns × Fin P → ℤ × ℤ) =>
          msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            ((B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            + (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
            x.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ'
            (fun j => out (c0 j).1) n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none)
            (qh + ns + 1) (((x.1.1.1, (x.1.1.2, fun s j => v (s, j))), x.1.2), x.2)))
            + (1 / 2 : ℝ) ^ 74))
        + (mixQ (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k ×
            Fin N) ⊕ Fin ns) → Ch) × (Ω0 × (Fin n → S))) × (Fin ns → Ch))
            (v : Fin ns × Fin P → ℤ × ℤ) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ'
            (fun j => out (c0 j).1) n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none)
            (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))), x.2))
          - mixQ (boxI M) (Qid σ2) (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k ×
              Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × (Ω0 × (Fin n → S)))) × (Fin ns → Ch))
            (v : Fin ns × Fin P → ℤ × ℤ) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ'
            (fun j => out (c0 j).1) n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none)
            x.1.2.1 ((x.1.1, (x.1.2.2, fun s j => v (s, j))), x.2))
          + 2 * (1 / 2 : ℝ) ^ 74)
        + ((ns * ns + (qh + 1) * ns : ℕ) : ℝ) * (μ + (1 / 2 : ℝ) ^ 74)
        + ((qh * ns : ℕ) : ℝ) * (μ + (1 / 2 : ℝ) ^ 74)
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ))
          / Fintype.card S
        + ((ns * P : ℕ) : ℝ) * (1 / 4 : ℝ) ^ R := by
  obtain ⟨M, hgrid⟩ := hd_ckd_grid (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc
    henc ρ0 t sk sP eP step lvl D hbs hbe hsP heP hs0 he0 hlvl hh hNe hNG hσ hσ41 hδ0 hδ hlo hhi
    γ' c0 n ns qh m x0 hkP hk μ hμ0 aK hgood hpk0 hm hμ hfit hq hs e0 ht w0 hinj
  obtain ⟨hne, -⟩ := grid_facts hh hNe hNG hσ hσ41 hδ0 hδ hlo hhi
  obtain ⟨a0⟩ := hne
  have hNr : (NG : ℝ) = 2 ^ 127 := by rw [hNe]; norm_num
  have hh6 : hG ≤ 1 / 1000000 := by
    have e : hG = 1 / 2 ^ 127 := by
      rw [hNr] at hNG
      field_simp
      linarith
    rw [e]
    norm_num
  have : Nonempty (Fin R → Box NG) := ⟨fun _ => embG hG NG a0⟩
  have hK : ∀ a, (univ.filter fun s : Fin R → Box NG => firstAcc (decG hG NG) s = some a).card
      = (univ.filter fun s : Fin R → Box NG => firstAcc (decG hG NG) s = some a0).card :=
    fun a => fib_eq (decG_iff hG NG) a a0
  refine ⟨M, le_trans (loop_runs (firstAcc (decG hG NG))
      (univ.filter fun s : Fin R → Box NG => firstAcc (decG hG NG) s = some a0).card
      (fun a => by
        convert hK a using 2
        ext s
        simp only [mem_filter, mem_univ, true_and]) _ _ ?_)
    (add_le_add hgrid (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))⟩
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

end final

end

#print axioms hd_ckd_loop
