/-
The counted theorems for an adversary that is given the key.

In `raccoon_reduction_weak` and `prog_real_le` the adversary is one tree for every ω', so it
does not depend on the key, which is part of ω'. Both are stated for any finite Ω', so they
hold on each fibre of ω' with the adversary chosen for that fibre, and the counts add over
the fibres (`fibre_sum`). The adversary may then depend on all of ω', which holds the key, and
not on the tweak seeds or, in `prog_real_le_keyed`, the signer's coins.
-/
import Weak
import Prog

open Polynomial Classical

section fibre
variable {Q C Ω' T : Type} [Fintype Q] [Fintype C] [Fintype Ω'] [Fintype T]

/-- A count over (oracle, (ω', f)) is the sum over ω' of the counts on its fibre. -/
theorem fibre_sum (P : (Q → C) × (Ω' × T) → Prop) :
    Fintype.card {p : (Q → C) × (Ω' × T) // P p}
      = ∑ ω' : Ω', Fintype.card {p : (Q → C) × (Unit × T) // P (p.1, (ω', p.2.2))} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun p => ⟨p.1.2.1, ⟨(p.1.1, ((), p.1.2.2)), p.2⟩⟩
      invFun := fun s => ⟨(s.2.1.1, (s.1, s.2.1.2.2)), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem allRuns_fibre : allRuns Q C (Ω' × T) = ∑ _ω' : Ω', allRuns Q C (Unit × T) := by
  unfold allRuns
  simp only [Fintype.card_prod, Fintype.card_unit, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  ring

theorem keyed3 (P0 P1 P2 : (Q → C) × (Ω' × T) → Prop) (c d : ℕ)
    (h : ∀ ω' : Ω', Fintype.card {p : (Q → C) × (Unit × T) // P0 (p.1, (ω', p.2.2))} * c
      ≤ Fintype.card {p : (Q → C) × (Unit × T) // P1 (p.1, (ω', p.2.2))} * c
        + Fintype.card {p : (Q → C) × (Unit × T) // P2 (p.1, (ω', p.2.2))} * c
        + d * allRuns Q C (Unit × T)) :
    Fintype.card {p : (Q → C) × (Ω' × T) // P0 p} * c
      ≤ Fintype.card {p : (Q → C) × (Ω' × T) // P1 p} * c
        + Fintype.card {p : (Q → C) × (Ω' × T) // P2 p} * c + d * allRuns Q C (Ω' × T) := by
  rw [fibre_sum P0, fibre_sum P1, fibre_sum P2, allRuns_fibre, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω' _ => h ω'

theorem keyed2 (P0 P1 : (Q → C) × (Ω' × T) → Prop) (c d : ℕ)
    (h : ∀ ω' : Ω', Fintype.card {p : (Q → C) × (Unit × T) // P0 (p.1, (ω', p.2.2))} * c
      ≤ Fintype.card {p : (Q → C) × (Unit × T) // P1 (p.1, (ω', p.2.2))} * c
        + d * allRuns Q C (Unit × T)) :
    Fintype.card {p : (Q → C) × (Ω' × T) // P0 p} * c
      ≤ Fintype.card {p : (Q → C) × (Ω' × T) // P1 p} * c + d * allRuns Q C (Ω' × T) := by
  rw [fibre_sum P0, fibre_sum P1, allRuns_fibre, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω' _ => h ω'

end fibre

section prog
variable {Kq W C Sg Msg MsgB Coin Out Ω' : Type} [Fintype Ω'] [Fintype Coin] [Fintype Kq]
  [Fintype W] [Fintype C]

/-- `prog_real_le` for an adversary that depends on ω', which holds the key. -/
theorem prog_real_le_keyed (key : Ω' → Msg → Kq) (Wf : Ω' → Coin → W)
    (sg : Ω' → Coin → C → Sg) (N q m : ℕ) (c0 : Coin) (a : Ω' → SA Kq W C Sg Msg Out)
    (win : (Kq × (W ⊕ Fin N) → C) → Ω' × (Fin N → Coin) → Out × ℕ × List Msg → Prop)
    (hm : ∀ ω w, (Finset.univ.filter fun c : Coin => Wf ω c = w).card ≤ m)
    (hfit : ∀ ω, (a ω).fits N) (hq : ∀ ω, (a ω).asks q) :
    Fintype.card {p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) //
        win p.1 p.2 (runRealP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2))
          p.1 ((a p.2.1).lift N) 0 0 [])}
        * (Fintype.card Coin * Fintype.card (Fin N → Coin))
      ≤ Fintype.card {p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) //
          win (p.1 ∘ (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2)).φ N) p.2
            (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2))
              p.1 ((a p.2.1).lift N) 0 0 [])}
          * (Fintype.card Coin * Fintype.card (Fin N → Coin))
        + q * m * N * Fintype.card Coin ^ N
          * allRuns (Kq × (W ⊕ Fin N)) C (Ω' × (Fin N → Coin)) := by
  have h := keyed2
    (fun p => win p.1 p.2 (runRealP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N
      (str c0 N p.2.2)) p.1 ((a p.2.1).lift N) 0 0 []))
    (fun p => win (p.1 ∘ (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2)).φ N)
      p.2 (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2))
        p.1 ((a p.2.1).lift N) 0 0 []))
    (Fintype.card Coin * Fintype.card (Fin N → Coin)) (q * m * N * Fintype.card Coin ^ N)
    fun ω' => ?_
  · convert h
  exact prog_real_le (fun _ => key ω') (fun _ => Wf ω') (fun _ => sg ω') N q m c0 (a ω')
    (fun G ω o => win G (ω', ω.2) o) (fun _ => hm ω') (hfit ω') (hq ω')

end prog

section reduction
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω' S : Type} [Fintype S] [Fintype Ω'] [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]

/-- `raccoon_reduction_weak` for an adversary that depends on ω', which holds the key. -/
theorem raccoon_reduction_keyed (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω' → MV q (Fin k × Fin N)) (sk : Ω' → MV q (Fin ℓ × Fin N))
    (pk : Ω' → Rho → MV q (Fin k × Fin N)) (s' : Ω' → Rho → MV q (Fin ℓ × Fin N))
    (e' : Ω' → Rho → MV q (Fin k × Fin N)) (step : Rho → Rho → Rho)
    (ok : List Rho → Rho → Prop)
    (cs : Ω' → ℕ → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (n qh m : ℕ) (x0 : S)
    (a : Ω' → Adv (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch Rho
      ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pk ω ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S => pk ω (step par (g y)) = v).card ≤ m)
    (hkey : ∀ ω ρ, pk ω ρ = t ω + A (s' ω ρ) + e' ω ρ)
    (h0 : ∀ ω, ‖s' ω ρ0‖ ≤ bs ∧ ‖e' ω ρ0‖ ≤ be)
    (hfit : ∀ ω, (a ω).fits n) (hq : ∀ ω, (a ω).asks qh) :
    Fintype.card {p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × (Ω' × (Fin n → S)) //
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk p.2.1 o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runReal (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1) step ok (cs p.2.1) n p.2.2)
            p.1 (a p.2.1) [] 0 [])}
        * (Fintype.card S * Fintype.card (Fin n → S))
      ≤ Fintype.card {p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × (Ω' × (Fin n → S)) //
          shortEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc (t p.2.1) (pk p.2.1) (s' p.2.1) p.1
            (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1) step ok (cs p.2.1) n p.2.2)
              p.1 (a p.2.1) [] 0 [])}
          * (Fintype.card S * Fintype.card (Fin n → S))
        + Fintype.card {p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × (Ω' × (Fin n → S)) //
          ∃ ρ ∈ (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1) step ok (cs p.2.1) n p.2.2)
              p.1 (a p.2.1) [] 0 []).2.1, bs < ‖s' p.2.1 ρ‖ ∨ be < ‖e' p.2.1 ρ‖}
          * (Fintype.card S * Fintype.card (Fin n → S))
        + ((qh + n + 1) * m * n * Fintype.card S ^ n
          + 2 * ((qh + n + 1) * m * n * Fintype.card S ^ n))
          * allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
              (Ω' × (Fin n → S)) := by
  have h := keyed3
    (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × (Ω' × (Fin n → S)) => (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk p.2.1 o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runReal (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1) step ok (cs p.2.1) n p.2.2)
            p.1 (a p.2.1) [] 0 []))
    (fun p => shortEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc (t p.2.1) (pk p.2.1) (s' p.2.1) p.1
            (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1) step ok (cs p.2.1) n p.2.2)
              p.1 (a p.2.1) [] 0 []))
    (fun p => ∃ ρ ∈ (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1) step ok (cs p.2.1) n p.2.2)
              p.1 (a p.2.1) [] 0 []).2.1, bs < ‖s' p.2.1 ρ‖ ∨ be < ‖e' p.2.1 ρ‖)
    (Fintype.card S * Fintype.card (Fin n → S))
    ((qh + n + 1) * m * n * Fintype.card S ^ n
          + 2 * ((qh + n + 1) * m * n * Fintype.card S ^ n))
    fun ω' => ?_
  · convert h
  exact raccoon_reduction_weak g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0
    (fun _ => t ω') (fun _ => sk ω') (fun _ => pk ω') (fun _ => s' ω') (fun _ => e' ω')
    step ok (fun _ => cs ω') n qh m x0 (a ω') (fun _ => hpk0 ω') (fun _ => hm ω')
    (fun _ => hkey ω') (fun _ => h0 ω') (hfit ω') (hq ω')

end reduction

#print axioms prog_real_le_keyed
#print axioms raccoon_reduction_keyed
