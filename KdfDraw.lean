/-
The step of `hd_ckd_draw` for any adversary of Game.lean, so that it applies to `hd_kdf`.

`draw_mc`: the coins that give one commitment number at most the floor of (μ + 2^-74) of all.
`rhs_draw`: the bound of `hd_final2` with masks γ' of P outputs of a sampler f on uniform
draws and that count is at most the bound with the MSIS and Hint-MLWE terms taken under the
ideal weights Q, 2^-74 added to each, and μ + 2^-74 for the chance of one commitment.
-/
import CkdDraw
import Kdf

open Finset Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S ι α Ω₁ : Type} [Fintype S] [Fintype Ω0] [Fintype Ω₁]
  [Fintype MsgB] [Fintype Ch] [DecidableEq Ω₁] [DecidableEq α]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S] [Nonempty Ω₁] {P : ℕ}

open Polynomial in
theorem draw_mc
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N))
    (f : Ω₁ → α) (T : Finset α) (hT : ∀ ω, f ω ∈ T)
    (Q : α → ℝ) (hQ : ∀ c ∈ T, 0 < Q c) (hQ1 : ∑ c ∈ T, Q c ≤ 1)
    (hx : ∑ c ∈ T, law f c ^ 2 / Q c ≤ 1 + (1 / 2 : ℝ) ^ 178)
    (γ' : (Fin P → α) → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N))
    (hkP : P ≤ 1152 * 2 ^ 20) (μ : ℝ) (hμ0 : 0 ≤ μ)
    (hμ : ∀ w, ∑ g ∈ (Fintype.piFinset fun _ : Fin P => T).filter
        (fun g => rndV q Pw midw (A (γ' g).1 + (γ' g).2) = w), ∏ j, Q (g j) ≤ μ)
    (w : MV (q / Pw) (Fin k × Fin N)) :
    (Finset.univ.filter fun c : Fin P → Ω₁ =>
      rndV q Pw midw (A ((γ' ∘ fun c j => f (c j)) c).1 + ((γ' ∘ fun c j => f (c j)) c).2)
        = w).card ≤ ⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ := by
  have hιP : Fintype.card (Fin P) ≤ 1152 * 2 ^ 20 := by
    simpa using hkP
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
  exact Nat.le_floor (hmcR w)

open Polynomial in
theorem rhs_draw (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (h : X ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ) *
        (((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → (Fin
        P → Ω₁)))) × (Fin (qh + ns + 1) → Ch)) × Ch => msisSol A (pairSemi (q' := q) (1 : ℝ)
        zero_le_one) ((B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q
        % Pw : ℕ)) * Real.sqrt (k * N)) + (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt :
        ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))) y.1.1.1 (extU2 ch A (C (Pt : ZMod q))
        (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ
        * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) *
        Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) (γ' ∘ fun
        (c : Fin P → Ω₁) j => f (c j)) c0 n ns w0 adv (qh + ns + 1) y)).card : ℝ) / (Fintype.card
        ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → (Fin P → Ω₁)))) × (Fin (qh + ns +
        1) → Ch)) * Fintype.card Ch))) + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) ×
        MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → (Fin
        P → Ω₁)))) × (Fin ns → Ch) => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw
        midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be)
        + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step
        (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) (γ' ∘ fun (c : Fin P → Ω₁) j => f (c j))
        c0 n ns w0 adv (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ) / Fintype.card ((((MV q (Fin
        k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) ×
        (Fin ns → (Fin P → Ω₁)))) × (Fin ns → Ch)) - ((Finset.univ.filter fun y : (((MV q (Fin k ×
        Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0
        × (Fin n → S)) × (Fin ns → (Fin P → Ω₁))))) × (Fin ns → Ch) => gameEvS ch A (C (Pt : ZMod
        q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B
        + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) *
        Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) (γ' ∘ fun
        (c : Fin P → Ω₁) j => f (c j)) c0 n ns w0 adv y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ) /
        Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch)
        × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → (Fin P → Ω₁))))) × (Fin ns →
        Ch))) + ((ns * ⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ * ns + (qh + 1) * ⌊(μ
        + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ * ns : ℕ) : ℝ) / Fintype.card (Fin P →
        Ω₁) + ((qh * ⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ * ns : ℕ) : ℝ) /
        Fintype.card (Fin P → Ω₁) + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n
        : ℕ) : ℝ)) / Fintype.card S) :
    X ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ) * (mixQ T Q
        (fun (x : ((MV q (Fin k × Fin N) × (Ω0 × (Fin n → S))) × (Fin (qh + ns + 1) → Ch)) × Ch) (v
        : Fin ns × Fin P → α) => msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one) ((B + τ * (D *
        bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k *
        N)) + (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw :
        ℕ)) * Real.sqrt (k * N))) x.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw
        midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be)
        + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step
        (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ' (fun j => f (c0 j)) n ns w0 adv (qh +
        ns + 1) (((x.1.1.1, (x.1.1.2, fun s j => v (s, j))), x.1.2), x.2))) + (1 / 2 : ℝ) ^ 74)) +
        (mixQ T Q (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)
        → Ch) × (Ω0 × (Fin n → S))) × (Fin ns → Ch)) (v : Fin ns × Fin P → α) => gameEvS ch A (C
        (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw) (pairSemi (q' := q) (1 : ℝ)
        zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q
        % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ =>
        eP) γ' (fun j => f (c0 j)) n ns w0 adv (t x.1.2.1) ((x.1.1, (x.1.2, fun s j => v (s, j))),
        x.2)) - mixQ T Q (fun (x : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕
        Fin ns) → Ch) × (MV q (Fin k × Fin N) × (Ω0 × (Fin n → S)))) × (Fin ns → Ch)) (v : Fin ns ×
        Fin P → α) => gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
        (pairSemi (q' := q) (1 : ℝ) zero_le_one) (B + τ * (D * bs) + τ * (D * be) + (τ * (midt + (q
        % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)) enc ρ0 g step (okD lvl D ρ0) sk
        e0 (fun _ => sP) (fun _ => eP) γ' (fun j => f (c0 j)) n ns w0 adv x.1.2.1 ((x.1.1,
        (x.1.2.2, fun s j => v (s, j))), x.2)) + 2 * (1 / 2 : ℝ) ^ 74) + ((ns * ns + (qh + 1) * ns
        : ℕ) : ℝ) * (μ + (1 / 2 : ℝ) ^ 74) + ((qh * ns : ℕ) : ℝ) * (μ + (1 / 2 : ℝ) ^ 74) + ((((qh
        + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  have hι : Fintype.card (Fin ns × Fin P) ≤ 1152 * 2 ^ 20 := by
    simpa using hk
  have hιP : Fintype.card (Fin P) ≤ 1152 * 2 ^ 20 := by
    simpa using hkP
  have hε : (0 : ℝ) ≤ μ + (1 / 2 : ℝ) ^ 74 := by positivity
  have hcard : (0 : ℝ) < Fintype.card (Fin P → Ω₁) := by exact_mod_cast Fintype.card_pos
  have hmcle : ((⌊(μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁)⌋₊ : ℕ) : ℝ)
      ≤ (μ + (1 / 2 : ℝ) ^ 74) * Fintype.card (Fin P → Ω₁) :=
    Nat.floor_le (mul_nonneg hε hcard.le)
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
            (fun j => f (c0 j)) n ns w0 adv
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
            (fun j => f (c0 j)) n ns w0 adv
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
            (fun j => f (c0 j)) n ns w0 adv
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

#print axioms draw_mc
#print axioms rhs_draw
