/-
The reduction's win in Z_q[x]/(x^N+1): a forgery that verifies in the reduction's transcript
of `Joined`, under the account key or the key of an issued handle, yields z' and a residual for the base key
under the base oracle on ⟨μ, ρ⟩, within the bound of `raccoon_residual`.
-/
import Poly
import Bad

open Polynomial Classical

variable {q N k : ℕ} [NeZero q] [NeZero N]

theorem raccoon_win_residual {ℓ Pt Pw midt midw : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
    {Msg MsgB Rho ι Ch : Type} (ch : Ch → (ZMod q)[X])
    (H : MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → (ZMod q)[X])
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB) (t : MV q (Fin k × Fin N)) (sk : MV q (Fin ℓ
      × Fin N)) (ρ0 : Rho)
    (pk : Rho → MV q (Fin k × Fin N)) (s' : Rho → MV q (Fin ℓ × Fin N))
    (e' : Rho → MV q (Fin k × Fin N)) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (ρs : ℕ → Rho)
    (cs : ℕ → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (F : List Rho)
    (hd : distinctKeys pk t ρ0 F) (hpk0 : pk ρ0 = t)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (hkey : ∀ ρ, pk ρ = t + A (s' ρ) + e' ρ)
    (μ : Msg) (ρ : Rho)
    (σ : (ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))
    (s : Finset ι) (u : ι → (ZMod q)[X])
    (hu : ∀ i ∈ s, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) (hc : σ.1 = ∑ i ∈ s, u i)
    (hiss : ρ = ρ0 ∨ ρ ∈ F)
    (hv : verify (H ∘ (schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc t sk
        ρ0 pk s' step ok ρs cs).φ F) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
      (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk ρ) (enc μ none) σ) :
    rverify H A (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one)
      (B + s.card * ‖s' ρ‖ + s.card * ‖e' ρ‖
        + (s.card * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
      t (enc μ (some (pk ρ))) (σ.1, σ.2.1 - σ.1 • s' ρ,
        commit A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (pk ρ) σ) :=
  raccoon_residual H _ A B hPt hmidt hqt hPw hmidw hqw t (pk ρ) (e' ρ)
    (s' ρ) (enc μ none) (enc μ (some (pk ρ))) σ s u hu hc (hkey _)
    (fun w => redir_apply (lookupL pk t ρ0 F) enc t henc H (pk ρ) ρ
      (lookupL_may pk t ρ0 F hd hpk0 ρ hiss) μ w) hv

theorem rverify_mono {R L M W Msg : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup W] {H : M × Msg × W → R} {A : L →ₗ[R] M}
    {up : W → M} {Nm : AddGroupSeminorm (L × M)} {B B' : ℝ} {t : M} {μ : Msg} {σ : R × L × W}
    (h : rverify H A up Nm B t μ σ) (hB : B ≤ B') : rverify H A up Nm B' t μ σ :=
  ⟨h.1, h.2.trans hB⟩

#print axioms raccoon_win_residual
