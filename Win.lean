/-
What the reduction's win is worth: a forgery that verifies in the reduction's transcript,
under the redirected oracle and the account key or the key of an issued handle, converts to a signature that
verifies under the base key and the base oracle on ⟨μ, ρ⟩, with the bound raised as in
`forgery_transfers`. `fresh_pair` of `Redir` says ⟨μ, ρ⟩ was not asked of the base signer
when μ was not signed under ρ.
-/
import Joined

open Classical

variable {R L M W Msg MsgB Rho Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [SeminormedAddCommGroup M] [Module R M] [AddCommGroup W]

theorem win_transfers (ch : Ch → R) (H : M × MsgB × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (Nrm : AddGroupSeminorm (L × W)) (nL : L → ℝ) (B κ : ℝ)
    (hNL : ∀ x : L, Nrm (x, 0) ≤ nL x)
    (hrnd : ∀ a b : M, Nrm (0, rnd a - rnd b) ≤ ‖a - b‖ + κ)
    (enc : Msg → Option M → MsgB) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) (F : List Rho) (hd : distinctKeys pk t ρ0 F) (hpk0 : pk ρ0 = t)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (δ : M) (δρ e' : Rho → M) (hkey : ∀ ρ, pk ρ = t + A (s' ρ) + e' ρ)
    (hth : p • rt t = t - δ) (hthρ : ∀ ρ, p • rt (pk ρ) = pk ρ - δρ ρ)
    (μ : Msg) (ρ : Rho) (σ : R × L × W) (hiss : ρ = ρ0 ∨ ρ ∈ F)
    (hv : verify (H ∘ (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs).φ F) A p rt rnd
      Nrm B (pk ρ) (enc μ none) σ) :
    verify H A p rt rnd Nrm (B + nL (σ.1 • s' ρ) + ‖σ.1 • e' ρ‖ + ‖σ.1 • (δρ ρ - δ)‖ + κ) t
      (enc μ (some (pk ρ))) (conv A p rt rnd (pk ρ) t (-(s' ρ)) σ) :=
  forgery_transfers H _ A p rt rnd Nrm nL B κ hNL hrnd t (pk ρ) δ (δρ ρ)
    (e' ρ) (s' ρ) (enc μ none) (enc μ (some (pk ρ))) σ (hkey _) hth (hthρ _)
    (fun w => redir_apply (lookupL pk t ρ0 F) enc t henc H (pk ρ) ρ
      (lookupL_may pk t ρ0 F hd hpk0 ρ hiss) μ w) hv

#print axioms win_transfers
