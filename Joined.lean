/-
`Game.Sys` built from the scheme of `Thm3`, so that `until_bad` speaks about Raccoon-G's signer.

Queries are (key, message, commitment). After n tweaks a query at a key one of them gives goes
to the base key with that tweak in the message. `scheme_until_bad` is `until_bad` for this
system, with `good` the runs in which no two of the first N tweaks give one key.
-/
import Thm3
import Game

open Classical

variable {R L M W Msg Rho : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The first of the first n tweaks whose key is v. -/
noncomputable def lookupN (pk : Rho → M) (ρs : ℕ → Rho) (n : ℕ) (v : M) : Option Rho :=
  if h : ∃ i, i < n ∧ pk (ρs i) = v then some (ρs (Nat.find h)) else none

theorem lookupN_issued (pk : Rho → M) (ρs : ℕ → Rho) (N : ℕ)
    (hinj : ∀ i < N, ∀ j < N, pk (ρs i) = pk (ρs j) → ρs i = ρs j) (i : ℕ) (hi : i < N) :
    lookupN pk ρs N (pk (ρs i)) = some (ρs i) := by
  have h : ∃ j, j < N ∧ pk (ρs j) = pk (ρs i) := ⟨i, hi, rfl⟩
  unfold lookupN
  rw [dif_pos h]
  obtain ⟨hlt, heq⟩ := Nat.find_spec h
  exact congrArg some (hinj _ hlt _ hi heq)

/-- The game's system for the scheme: `pk ρ` and `s + s' ρ` are the key pair a tweak gives,
the real signer signs with them, and the reduction converts a base signature on ⟨μ, ρ⟩. -/
noncomputable def schemeSys (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) : Sys (M × Msg × W) R Rho (R × L × W) Msg (L × M) where
  ρs := ρs
  cs := cs
  issued n ρ := ∃ i, i < n ∧ ρs i = ρ
  φ n := redirect (lookupN pk ρs n) enc t
  signR G ρ μ c := sign G A p rt rnd (pk ρ) (s + s' ρ) μ c.1 c.2
  signS H ρ μ c := conv A p rt rnd t (pk ρ) (s' ρ) (sign H A p rt rnd t s (enc μ ρ) c.1 c.2)

/-- The two signers agree when no two of the first N tweaks give one key. -/
theorem scheme_hsign (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) (N : ℕ)
    (hinj : ∀ i < N, ∀ j < N, pk (ρs i) = pk (ρs j) → ρs i = ρs j)
    (H : M × Msg × W → R) :
    ∀ n ≤ N, ∀ ρ, (schemeSys A p rt rnd enc t s pk s' ρs cs).issued n ρ → ∀ μ c,
      (schemeSys A p rt rnd enc t s pk s' ρs cs).signR
          (H ∘ (schemeSys A p rt rnd enc t s pk s' ρs cs).φ N) ρ μ c
        = (schemeSys A p rt rnd enc t s pk s' ρs cs).signS H ρ μ c := by
  rintro n hn ρ ⟨i, hi, rfl⟩ μ c
  exact sign_sim_redirect _ enc H A p rt rnd t (pk (ρs i)) s (s' (ρs i)) μ (ρs i) c.1 c.2
    (lookupN_issued pk ρs N hinj i (lt_of_lt_of_le hi hn))

section counting
variable {Ω Out : Type} [Fintype Ω] [Fintype M] [Fintype Msg] [Fintype W] [Fintype R]

/-- No two of the first N tweaks give one key. -/
def distinctKeys (pk : Rho → M) (ρs : ℕ → Rho) (N : ℕ) : Prop :=
  ∀ i < N, ∀ j < N, pk (ρs i) = pk (ρs j) → ρs i = ρs j

/-- `until_bad` for the scheme: ω carries the key pair, the tweaks and the signer's coins. -/
theorem scheme_until_bad (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : Ω → M) (s : Ω → L) (pk : Ω → Rho → M) (s' : Ω → Rho → L)
    (ρs : Ω → ℕ → Rho) (cs : Ω → ℕ → L × M) (N : ℕ)
    (a : Adv (M × Msg × W) R Rho (R × L × W) Msg Out)
    (win : (M × Msg × W → R) → Ω → Out × ℕ × List Msg → Prop) :
    UntilBad (fun ω => schemeSys A p rt rnd enc (t ω) (s ω) (pk ω) (s' ω) (ρs ω) (cs ω)) N a win
      (fun ω => distinctKeys (pk ω) (ρs ω) N) :=
  until_bad _ N a win _ fun ω hg H =>
    scheme_hsign A p rt rnd enc (t ω) (s ω) (pk ω) (s' ω) (ρs ω) (cs ω) N hg H

end counting

#print axioms scheme_until_bad
