/-
What the reduction's win is worth: a forgery that verifies in the reduction's transcript,
under the redirected oracle and a key some issued tweak gives, converts to a signature that
verifies under the base key and the base oracle on ⟨μ, ρ⟩, with the bound raised as in
`forgery_transfers`. `fresh` of `Thm3` says ⟨μ, ρ⟩ was not asked of the base signer.
-/
import Joined

open Classical

variable {R L M W Msg Rho Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [SeminormedAddCommGroup M] [Module R M] [AddCommGroup W]

theorem win_transfers (ch : Ch → R) (H : M × Msg × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (Nrm : AddGroupSeminorm (L × W)) (nL : L → ℝ) (B κ : ℝ)
    (hNL : ∀ x : L, Nrm (x, 0) ≤ nL x)
    (hrnd : ∀ a b : M, Nrm (0, rnd a - rnd b) ≤ ‖a - b‖ + κ)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) (N : ℕ) (hd : distinctKeys pk t ρ0 ρs N)
    (δ : M) (δρ e' : Rho → M) (hkey : ∀ ρ, pk ρ = t + A (s' ρ) + e' ρ)
    (hth : p • rt t = t - δ) (hthρ : ∀ ρ, p • rt (pk ρ) = pk ρ - δρ ρ)
    (μ : Msg) (ρ : Rho) (σ : R × L × W)
    (hiss : (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).issued N ρ)
    (hv : verify (H ∘ (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).φ N) A p rt rnd Nrm B
      (pk ρ) μ σ) :
    verify H A p rt rnd Nrm (B + nL (σ.1 • s' ρ) + ‖σ.1 • e' ρ‖ + ‖σ.1 • (δρ ρ - δ)‖ + κ) t
      (enc μ ρ) (conv A p rt rnd (pk ρ) t (-(s' ρ)) σ) := by
  obtain ⟨i, hi, rfl⟩ := hiss
  exact forgery_transfers H _ A p rt rnd Nrm nL B κ hNL hrnd t (pk (ρs i)) δ (δρ (ρs i))
    (e' (ρs i)) (s' (ρs i)) μ (enc μ (ρs i)) σ (hkey _) hth (hthρ _)
    (fun w => redirect_apply (lookupN pk t ρ0 ρs N) enc t H (pk (ρs i)) (ρs i)
      (lookupN_issued pk t ρ0 ρs N hd i hi) μ w) hv

#print axioms win_transfers
