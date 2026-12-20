/-
The reduction of the hd game as an adversary against the base signer.

`toSA` is the reduction as an `SA`: it issues the tweaks itself, sends a hash query through
the redirect, asks the base signer for ⟨μ, ρ⟩ and converts the answer. `toSA_run`: its run in
the base game of `Prog.lean` with oracle G is the run `runSim` of `schemeSys` with the oracle
G restricted to the commitments, which is the run `raccoon_reduction_weak` counts short
vectors in. `link_count` is that as a count, so the short-vector term of the hd theorem is
the left side of `prog_real_le` for this adversary.
-/
import Keyed

open Classical

variable {R L M W Msg Rho Ch Out : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The base signer as a function of its coins and the challenge hash. -/
def baseSg (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (t : M) (s : L) :
    L × M → Ch → R × L × W :=
  fun c x => (ch x, ch x • s + c.1,
    rnd (A c.1 + c.2) - rnd (A (ch x • s + c.1) - (p * ch x) • rt t))

/-- At most m signatures asked for on any path. -/
def Adv.signs {Q C Rho Sg Msg Out : Type} : Adv Q C Rho Sg Msg Out → ℕ → Prop
  | .done _, _ => True
  | .hash _ k, m => ∀ c, (k c).signs m
  | .rand k, m => ∀ ρ, (k ρ).signs m
  | .sign _ _ _, 0 => False
  | .sign _ _ k, m + 1 => ∀ o, (k o).signs m

/-- The reduction. The state is the number of tweaks issued and the messages asked. -/
noncomputable def toSA (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L) (ρs : ℕ → Rho) :
    Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out → ℕ → List Msg →
      SA (M × Msg) W Ch (R × L × W) Msg (Out × ℕ × List Msg)
  | .done o, n, ML => .done (o, n, ML)
  | .hash x k, n, ML =>
    .hash ((redirect (lookupN pk t ρ0 ρs n) enc t x).1,
        (redirect (lookupN pk t ρ0 ρs n) enc t x).2.1)
      (redirect (lookupN pk t ρ0 ρs n) enc t x).2.2
      fun c => toSA A p rt rnd enc t ρ0 pk s' ρs (k c) n ML
  | .rand k, n, ML => toSA A p rt rnd enc t ρ0 pk s' ρs (k (ρs n)) (n + 1) ML
  | .sign μ ρ k, n, ML =>
    if ∃ i, i < n ∧ ρs i = ρ then
      .sign (enc μ ρ) fun o => toSA A p rt rnd enc t ρ0 pk s' ρs
        (k (o.map (conv A p rt rnd t (pk ρ) (s' ρ)))) n (μ :: ML)
    else toSA A p rt rnd enc t ρ0 pk s' ρs (k none) n ML

theorem toSA_run (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) {Coin : Type} (γ : Coin → L × M) (cs : ℕ → Coin) (N' : ℕ)
    (G : (M × Msg) × (W ⊕ Fin N') → Ch)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out) (n j n' : ℕ) (ML Ml' : List Msg) :
    (runReal (progSys (fun μ => (t, μ)) (fun c : Coin => rnd (A (γ c).1 + (γ c).2))
        (fun c => baseSg ch A p rt rnd t s (γ c)) N' cs) G
        ((toSA A p rt rnd enc t ρ0 pk s' ρs a n ML).lift N') n' j Ml').1
      = runSim (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs fun i => γ (cs i))
          (fun x => G ((x.1, x.2.1), .inl x.2.2)) a n j ML := by
  induction a generalizing n j n' ML Ml' with
  | done o => rfl
  | hash x k ih =>
    simp only [toSA, SA.lift, runReal, runSim]
    exact ih _ n j n' ML Ml'
  | rand k ih =>
    simp only [toSA, runSim]
    exact ih _ (n + 1) j n' ML Ml'
  | sign μ ρ k ih =>
    by_cases hi : ∃ i, i < n ∧ ρs i = ρ
    · simp only [toSA, if_pos hi, SA.lift, runReal, runSim, progSys, schemeSys, if_true]
      refine Eq.trans ?_ (if_pos hi).symm
      exact ih _ n (j + 1) (n' + 1) (μ :: ML) (enc μ ρ :: Ml')
    · simp only [toSA, if_neg hi, runSim, schemeSys]
      refine Eq.trans ?_ (if_neg hi).symm
      exact ih none n j n' ML Ml'

theorem SA.fits_succ {Kq W C Sg Msg Out : Type} (a : SA Kq W C Sg Msg Out) (m : ℕ)
    (h : a.fits m) : a.fits (m + 1) := by
  induction a generalizing m with
  | done o => trivial
  | hash κ w k ih => exact fun c => ih c m (h c)
  | sign μ k ih =>
    cases m with
    | zero => exact h.elim
    | succ m => exact fun o => ih o _ (h o)

theorem toSA_fits (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L) (ρs : ℕ → Rho)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out) (m n : ℕ) (ML : List Msg)
    (hs : a.signs m) : (toSA A p rt rnd enc t ρ0 pk s' ρs a n ML).fits m := by
  induction a generalizing m n ML with
  | done o => trivial
  | hash x k ih =>
    simp only [toSA]
    exact fun c => ih c m n ML (hs c)
  | rand k ih =>
    simp only [toSA]
    exact ih _ m (n + 1) ML (hs _)
  | sign μ ρ k ih =>
    cases m with
    | zero => exact hs.elim
    | succ m =>
      by_cases hi : ∃ i, i < n ∧ ρs i = ρ
      · simp only [toSA, if_pos hi]
        exact fun o => ih _ m n _ (hs _)
      · simp only [toSA, if_neg hi]
        exact SA.fits_succ _ _ (ih none m n ML (hs none))

theorem toSA_asks (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L) (ρs : ℕ → Rho)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out) (q n : ℕ) (ML : List Msg)
    (hq : a.asks q) : (toSA A p rt rnd enc t ρ0 pk s' ρs a n ML).asks q := by
  induction a generalizing q n ML with
  | done o => trivial
  | hash x k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      simp only [toSA]
      exact fun c => ih c q n ML (hq c)
  | rand k ih =>
    simp only [toSA]
    exact ih _ q (n + 1) ML (hq _)
  | sign μ ρ k ih =>
    by_cases hi : ∃ i, i < n ∧ ρs i = ρ
    · simp only [toSA, if_pos hi]
      exact fun o => ih _ q n _ (hq _)
    · simp only [toSA, if_neg hi]
      exact ih none q n ML (hq none)

section counting
variable {A' B' W' C' Ω : Type} [Fintype A'] [Fintype B'] [Fintype W'] [Fintype C'] [Fintype Ω]

/-- A uniform oracle on the widened points, restricted to the commitments, is uniform. -/
theorem inl_count (N' : ℕ) (P : (A' × B' × W' → C') × Ω → Prop) :
    Fintype.card {p : ((A' × B') × (W' ⊕ Fin N') → C') × Ω //
        P (fun x => p.1 ((x.1, x.2.1), .inl x.2.2), p.2)}
      = Fintype.card {p : (A' × B' × W' → C') × Ω // P p}
        * Fintype.card ((A' × B') × Fin N' → C') := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun G => (⟨(fun x => G.1.1 ((x.1, x.2.1), .inl x.2.2), G.1.2), G.2⟩,
        fun y => G.1.1 (y.1, .inr y.2))
      invFun := fun p => ⟨(fun y => Sum.elim (fun w => p.1.1.1 (y.1.1, y.1.2, w))
        (fun j => p.2 (y.1, j)) y.2, p.1.1.2), p.1.2⟩
      left_inv := by
        rintro ⟨⟨G, ω⟩, h⟩
        refine Subtype.ext (Prod.ext (funext fun y => ?_) rfl)
        rcases y with ⟨κ, x | j⟩ <;> rfl
      right_inv := fun _ => rfl }

end counting

/-- The runs of the reduction inside the hd theorem, counted as runs of the base game. -/
theorem link_count {Ω : Type} [Fintype Ω] [Fintype M] [Fintype Msg] [Fintype W] [Fintype Ch]
    (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : Ω → M) (s : Ω → L) (ρ0 : Rho) (pk : Ω → Rho → M)
    (s' : Ω → Rho → L) (ρs : Ω → ℕ → Rho) {Coin : Type} (γ : Coin → L × M)
    (cs : Ω → ℕ → Coin) (N' : ℕ)
    (a : Ω → Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out)
    (P : (M × Msg × W → Ch) → Ω → Out × ℕ × List Msg → Prop) :
    Fintype.card {y : ((M × Msg) × (W ⊕ Fin N') → Ch) × Ω //
        P (fun x => y.1 ((x.1, x.2.1), .inl x.2.2)) y.2
          (runReal (progSys (fun μ => (t y.2, μ)) (fun c : Coin => rnd (A (γ c).1 + (γ c).2))
            (fun c => baseSg ch A p rt rnd (t y.2) (s y.2) (γ c)) N' (cs y.2)) y.1
            ((toSA A p rt rnd enc (t y.2) ρ0 (pk y.2) (s' y.2) (ρs y.2) (a y.2) 0 []).lift N')
            0 0 []).1}
      = Fintype.card {y : (M × Msg × W → Ch) × Ω //
          P y.1 y.2 (runSim (schemeSys ch A p rt rnd enc (t y.2) (s y.2) ρ0 (pk y.2) (s' y.2)
            (ρs y.2) fun i => γ (cs y.2 i)) y.1 (a y.2) 0 0 [])}
        * Fintype.card ((M × Msg) × Fin N' → Ch) := by
  have h := inl_count N' (fun y : (M × Msg × W → Ch) × Ω =>
    P y.1 y.2 (runSim (schemeSys ch A p rt rnd enc (t y.2) (s y.2) ρ0 (pk y.2) (s' y.2)
      (ρs y.2) fun i => γ (cs y.2 i)) y.1 (a y.2) 0 0 []))
  refine Eq.trans ?_ h
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun y => ?_)
  rw [toSA_run]

#print axioms toSA_run
#print axioms link_count
