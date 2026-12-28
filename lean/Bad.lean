/-
Bounds on what an adversary of `Game` asks, and the stream a tuple of values starts.
-/
import Joined
import Count

open Classical

/-- The adversary asks for at most m tweaks on any path. -/
def Adv.fits {Q C Rho Sg Msg Out : Type} : Adv Q C Rho Sg Msg Out → ℕ → Prop
  | .done _, _ => True
  | .hash _ k, m => ∀ c, (k c).fits m
  | .rand _ _, 0 => False
  | .rand _ k, m + 1 => ∀ ρ, (k ρ).fits m
  | .sign _ _ k, m => ∀ o, (k o).fits m

/-- The adversary asks the hash at most q times on any path. -/
def Adv.asks {Q C Rho Sg Msg Out : Type} : Adv Q C Rho Sg Msg Out → ℕ → Prop
  | .done _, _ => True
  | .hash _ _, 0 => False
  | .hash _ k, q + 1 => ∀ c, (k c).asks q
  | .rand _ k, q => ∀ ρ, (k ρ).asks q
  | .sign _ _ k, q => ∀ o, (k o).asks q

/-- The stream a tuple of N values starts. -/
def str {Rho : Type} (ρ0 : Rho) (N : ℕ) (f : Fin N → Rho) (i : ℕ) : Rho :=
  if h : i < N then f ⟨i, h⟩ else ρ0

theorem Adv.fits_succ {Q C Rho Sg Msg Out : Type} (a : Adv Q C Rho Sg Msg Out) (m : ℕ)
    (h : a.fits m) : a.fits (m + 1) := by
  induction a generalizing m with
  | done o => trivial
  | hash x k ih => exact fun c => ih c m (h c)
  | rand par k ih =>
    cases m with
    | zero => exact absurd h (by simp [Adv.fits])
    | succ m => exact fun ρ => ih ρ m (h ρ)
  | sign μ ρ k ih => exact fun o => ih o m (h o)
