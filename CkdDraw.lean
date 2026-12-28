/-
`hd_ckd` with the signer's masks made by a sampler from uniform draws.

A coin is P draws from Ω₁ and the masks are γ' of the P outputs f. The law of f on T has
Σ_T law²/Q ≤ 1 + 2^-178, which is what `pair_bound` gives for the sampler. `hd_ckd_draw`: the
left side is the game with the sampler's own outputs. On the right the MSIS term and the two
Hint-MLWE terms are chances with the masks drawn from Q (`mixQ`), at a cost of 2^-74 each, and
the commitment collision terms take μ, a bound on the chance of one commitment under Q, plus
2^-74.
-/
import Ckd
import Draw
import MapCoin

open Finset Classical

noncomputable section

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S ι α Ω₁ : Type} [Fintype S] [Fintype Ω0] [Fintype Ω₁]
  [Fintype MsgB] [Fintype Ch] [DecidableEq Ω₁] [DecidableEq α]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S] [Nonempty Ω₁] {P : ℕ}

open Polynomial in
/-- `hd_ckd` with the signer's masks made by a sampler f from uniform draws. -/
theorem hd_ckd_draw (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (f : Ω₁ → α) (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (γ' : (Fin P → α) → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Fin P → Ω₁)
    (n ns qh m : ℕ) (x0 : S) (hkP : P ≤ 1152 * 2 ^ 20) (hk : ns * P ≤ 1152 * 2 ^ 20)
    (μ : ℝ) (hμ0 : 0 ≤ μ)
    (aK : MV q (Fin k × Fin N) → AdvK (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hμ : ∀ w, ∑ g ∈ (Fintype.piFinset fun _ : Fin P => T).filter
        (fun g => rndV q Pw midw (A (γ' g).1 + (γ' g).2) = w), ∏ j, Q (g j) ≤ μ)
    (hfit : ∀ key, (aK key).paths n) (hq : ∀ key, (aK key).asks qh)
    (hs : ∀ key, (aK key).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch) :
    (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → (Fin P → Ω₁))) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List Msg =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ o.1.1 ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A sP eP (t p.2.1.1) o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runK (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step (okD lvl D ρ0)
            (fun i => (γ' ∘ fun c j => f (c j)) (str c0 ns p.2.1.2 i)) n p.2.2) p.1 lvl D ρ0 (aK (t
                p.2.1.1))
            (fun _ => none) [] 0 [])) : ℝ)
        / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → (Fin P → Ω₁))) × (Fin n → S))
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (mixQ T Q (fun (x : ((MV q (Fin k × Fin N) × (Ω0 × (Fin n → S))) × (Fin (qh + ns + 1) →
              Ch)) × Ch)
            (v : Fin ns × Fin P → α) =>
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
            (fun j => f (c0 j)) n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none)
            (qh + ns + 1) (((x.1.1.1, (x.1.1.2, fun s j => v (s, j))), x.1.2), x.2)))
            + (1 / 2 : ℝ) ^ 74))
        + (mixQ T Q (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin
            ns) → Ch) × (Ω0 × (Fin n → S))) × (Fin ns → Ch))
            (v : Fin ns × Fin P → α) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ'
            (fun j => f (c0 j)) n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none)
            (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))), x.2))
          - mixQ T Q (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin
              ns) → Ch) × (MV q (Fin k × Fin N) × (Ω0 × (Fin n → S)))) × (Fin ns → Ch))
            (v : Fin ns × Fin P → α) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ'
            (fun j => f (c0 j)) n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none)
            x.1.2.1 ((x.1.1, (x.1.2.2, fun s j => v (s, j))), x.2))
          + 2 * (1 / 2 : ℝ) ^ 74)
        + ((ns * ns + (qh + 1) * ns : ℕ) : ℝ) * (μ + (1 / 2 : ℝ) ^ 74)
        + ((qh * ns : ℕ) : ℝ) * (μ + (1 / 2 : ℝ) ^ 74)
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ))
          / Fintype.card S := by
  have hι : Fintype.card (Fin ns × Fin P) ≤ 1152 * 2 ^ 20 := by
    simpa using hk
  have hιP : Fintype.card (Fin P) ≤ 1152 * 2 ^ 20 := by
    simpa using hkP
  have hε : (0 : ℝ) ≤ μ + (1 / 2 : ℝ) ^ 74 := by positivity
  have hcard : (0 : ℝ) < Fintype.card (Fin P → Ω₁) := by exact_mod_cast Fintype.card_pos
  have hmcR : ∀ w, ((Finset.univ.filter fun c : Fin P → Ω₁ =>
      rndV q Pw midw (A ((γ' ∘ fun c j => f (c j)) c).1 + ((γ' ∘ fun c j => f (c j)) c).2)
        = w).card : ℝ) ≤ (μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁) := by
    intro w
    have d := draw_prop f T hT Q hQ hQ1 hx hιP
      (fun g : Fin P → α => rndV q Pw midw (A (γ' g).1 + (γ' g).2) = w)
    have d2 := (abs_le.mp d).2
    rw [sub_le_iff_le_add', div_le_iff₀ hcard] at d2
    refine d2.trans (mul_le_mul_of_nonneg_right (add_le_add (hμ w) le_rfl) hcard.le)
  have hmcle : ((⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ : ℕ) : ℝ)
      ≤ (μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁) :=
    Nat.floor_le (mul_nonneg hε hcard.le)
  have h := hd_ckd (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP
    step lvl D hbs hbe hsP heP hs0 he0 hlvl (γ' ∘ fun (c : Fin P → Ω₁) j => f (c j)) c0 n ns qh m
    ⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ x0 aK hgood hpk0 hm
    (fun w => Nat.le_floor (hmcR w)) hfit hq hs e0 ht w0 hinj
  simp only [extU2_map, gameEvS_map] at h
  refine h.trans ?_
  have d1 := draw_via (X := ((MV q (Fin k × Fin N) × (Ω0 × (Fin n → S))) × (Fin (qh + ns + 1) →
      Ch)) × Ch)
    (Y := ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Fin P → Ω₁))) × (Fin (qh + ns +
        1) → Ch)) × Ch)
    ⟨fun y => ((((y.1.1.1, y.1.1.2.1), y.1.2), y.2), fun p => y.1.1.2.2 p.1 p.2),
      fun z => (((z.1.1.1.1, (z.1.1.1.2, fun s j => z.2 (s, j))), z.1.1.2), z.1.2),
      fun _ => rfl, fun _ => rfl⟩ f T hT Q hQ hQ1 hx hι
    (fun (x : ((MV q (Fin k × Fin N) × (Ω0 × (Fin n → S))) × (Fin (qh + ns + 1) → Ch)) × Ch)
            (v : Fin ns × Fin P → α) =>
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
            (fun j => f (c0 j)) n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none)
            (qh + ns + 1) (((x.1.1.1, (x.1.1.2, fun s j => v (s, j))), x.1.2), x.2)))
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
            (fun j => f (c0 j)) n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none)
            (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))), x.2))
  have d3 := draw_via (X := (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)
      → Ch) × (MV q (Fin k × Fin N) × (Ω0 × (Fin n → S)))) × (Fin ns → Ch))
    (Y := (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q
        (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Fin P → Ω₁)))) × (Fin ns → Ch))
    ⟨fun y => (((y.1.1, (y.1.2.1, y.1.2.2.1)), y.2), fun p => y.1.2.2.2 p.1 p.2),
      fun z => ((z.1.1.1, (z.1.1.2.1, (z.1.1.2.2, fun s j => z.2 (s, j)))), z.1.2),
      fun _ => rfl, fun _ => rfl⟩ f T hT Q hQ hQ1 hx hι
    (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q
        (Fin k × Fin N) × (Ω0 × (Fin n → S)))) × (Fin ns → Ch))
            (v : Fin ns × Fin P → α) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ'
            (fun j => f (c0 j)) n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none)
            x.1.2.1 ((x.1.1, (x.1.2.2, fun s j => v (s, j))), x.2))
  rw [Fintype.card_prod] at d1
  push_cast at d1
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_) le_rfl
  · refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact sub_le_iff_le_add'.mp (abs_le.mp d1).2
  · exact sub_close d2 d3
  · have e : ((ns * ⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ * ns
          + (qh + 1) * ⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ * ns : ℕ) : ℝ)
        = ((ns * ns + (qh + 1) * ns : ℕ) : ℝ)
          * (⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ : ℕ) := by
      push_cast
      ring
    rw [e, div_le_iff₀ hcard, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmcle (Nat.cast_nonneg _)
  · have e : ((qh * ⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ * ns : ℕ) : ℝ)
        = ((qh * ns : ℕ) : ℝ)
          * (⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ : ℕ) := by
      push_cast
      ring
    rw [e, div_le_iff₀ hcard, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmcle (Nat.cast_nonneg _)

end final

end

#print axioms hd_ckd_draw
