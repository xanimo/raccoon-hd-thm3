/-
The reduction's win in Z_q[x]/(x^N+1): a forgery that verifies in the reduction's transcript
of `Joined`, under a key an issued tweak gives, yields z' and a residual for the base key
under the base oracle on ⟨μ, ρ⟩, within the bound of `raccoon_residual`.
-/
import Poly
import Joined

open Polynomial Classical

variable {q N k : ℕ} [NeZero q] [NeZero N]

theorem raccoon_win_residual {ℓ Pt Pw midt midw : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
    {Msg Rho ι : Type}
    (H : MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → (ZMod q)[X])
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Rho → Msg) (t : MV q (Fin k × Fin N)) (sk : MV q (Fin ℓ × Fin N)) (ρ0 : Rho)
    (pk : Rho → MV q (Fin k × Fin N)) (s' : Rho → MV q (Fin ℓ × Fin N))
    (e' : Rho → MV q (Fin k × Fin N)) (ρs : ℕ → Rho)
    (cs : ℕ → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (n : ℕ)
    (hd : distinctKeys pk t ρ0 ρs n) (hkey : ∀ ρ, pk ρ = t + A (s' ρ) + e' ρ)
    (μ : Msg) (ρ : Rho)
    (σ : (ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))
    (s : Finset ι) (u : ι → (ZMod q)[X])
    (hu : ∀ i ∈ s, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) (hc : σ.1 = ∑ i ∈ s, u i)
    (hiss : (schemeSys A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc t sk ρ0 pk s'
      ρs cs).issued n ρ)
    (hv : verify (H ∘ (schemeSys A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc t sk
        ρ0 pk s' ρs cs).φ n) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
      (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk ρ) μ σ) :
    rverify H A (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one)
      (B + s.card * ‖s' ρ‖ + s.card * ‖e' ρ‖
        + (s.card * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
      t (enc μ ρ) (σ.1, σ.2.1 - σ.1 • s' ρ,
        commit A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (pk ρ) σ) := by
  obtain ⟨i, hi, rfl⟩ := hiss
  exact raccoon_residual H _ A B hPt hmidt hqt hPw hmidw hqw t (pk (ρs i)) (e' (ρs i))
    (s' (ρs i)) μ (enc μ (ρs i)) σ s u hu hc (hkey _)
    (fun w => redirect_apply (lookupN pk t ρ0 ρs n) enc t H (pk (ρs i)) (ρs i)
      (lookupN_issued pk t ρ0 ρs n hd i hi) μ w) hv

#print axioms raccoon_win_residual
