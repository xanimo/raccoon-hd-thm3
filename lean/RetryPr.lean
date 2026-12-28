/-
The retrying signer inside `hardPr`.

`retrySys` is a system whose signer takes R + 1 coins and signs with `retry`, the first coin
being the system's own. `retry_run`: its run is the system's unless `failC`. `hardPr_retry`:
an event of a game with extra randomness E, which implies an event W of the game without it
or an event F that at most b of every a coins give, has chance at most that of W plus b / a.
-/
import KdfHard
import Retry

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

section sys

variable {Q C Kx ι Rho Sg Msg Coin Coin0 : Type}

/-- `failC` depends on a system through its tweaks, its step and the signatures its coins
give. -/
theorem failC_congr (S : Sys Q C Rho Sg Msg Coin) (S0 : Sys Q C Rho Sg Msg Coin0)
    (acc : Rho → Msg → Sg → Prop) (G : Q → C) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) (hρ : S0.ρs = S.ρs) (hst : S0.step = S.step)
    (h : ∀ j ρ μ, S0.signR G ρ μ (S0.cs j) = S.signR G ρ μ (S.cs j))
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (j : ℕ) :
    failC S0 acc G nk lvl D ρ0 a Tb I j ↔ failC S acc G nk lvl D ρ0 a Tb I j := by
  induction a generalizing Tb I j with
  | done μ ρ σ => exact Iff.rfl
  | hash x k ih =>
    simp only [failC]
    exact ih _ _ _ _
  | kdf κ i k ih =>
    simp only [failC]
    cases hT : Tb (κ, i) with
    | some x => exact ih _ _ _ _
    | none =>
      simp only [hρ, hst]
      exact ih _ _ _ _
  | sign μ ρ k ih =>
    simp only [failC]
    by_cases hm : ρ = ρ0 ∨ ρ ∈ I
    · simp only [hm, ite_true]
      rw [h j ρ μ]
      exact or_congr Iff.rfl (ih _ _ _ _)
    · simp only [hm, ite_false]
      exact ih _ _ _ _

/-- The system whose signer has R more coins a signature and signs with the first that
passes `acc`. -/
def retrySys (S : Sys Q C Rho Sg Msg Coin) (acc : (Q → C) → Rho → Msg → Sg → Prop) (R : ℕ)
    (ex : ℕ → Fin R → Coin) : Sys Q C Rho Sg Msg (Fin (R + 1) → Coin) where
  ρs := S.ρs
  cs j := Fin.cons (S.cs j) (ex j)
  root := S.root
  step := S.step
  ok := S.ok
  φ := S.φ
  signR G ρ μ c := retry (acc G ρ μ) (S.signR G ρ μ) c
  signS G ρ μ c := S.signS G ρ μ (c 0)

theorem retry_run (S : Sys Q C Rho Sg Msg Coin) (acc : (Q → C) → Rho → Msg → Sg → Prop)
    (R : ℕ) (ex : ℕ → Fin R → Coin) (G : Q → C) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho)
    (j : ℕ) (M : List (Msg × Rho)) (hf : ¬ failC S (acc G) G nk lvl D ρ0 a Tb I j) :
    runC (retrySys S acc R ex) G nk lvl D ρ0 a Tb I j M = runC S G nk lvl D ρ0 a Tb I j M :=
  runC_retry S (retrySys S acc R ex) (acc G) G nk lvl D ρ0 rfl rfl
    (fun j ρ μ h => retry_first (acc G ρ μ) (S.signR G ρ μ) _ (by
      simpa only [retrySys, Fin.cons_zero] using h)) a Tb I j M hf

/-- `runC_retry` for the table the run ends with. -/
theorem tabC_retry {Coin' : Type} (S : Sys Q C Rho Sg Msg Coin) (S' : Sys Q C Rho Sg Msg Coin')
    (acc : Rho → Msg → Sg → Prop) (G : Q → C) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) (hρ : S'.ρs = S.ρs) (hst : S'.step = S.step)
    (h : ∀ j ρ μ, acc ρ μ (S.signR G ρ μ (S.cs j))
      → S'.signR G ρ μ (S'.cs j) = S.signR G ρ μ (S.cs j))
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (j : ℕ)
    (hf : ¬ failC S acc G nk lvl D ρ0 a Tb I j) :
    tabC S' G nk lvl D ρ0 a Tb I j = tabC S G nk lvl D ρ0 a Tb I j := by
  induction a generalizing Tb I j with
  | done μ ρ σ => rfl
  | hash x k ih =>
    simp only [tabC, failC] at hf ⊢
    exact ih _ _ _ _ hf
  | kdf κ i k ih =>
    simp only [tabC, failC] at hf ⊢
    cases hT : Tb (κ, i) with
    | some x =>
      simp only [hT] at hf ⊢
      exact ih _ _ _ _ hf
    | none =>
      simp only [hT, hρ, hst] at hf ⊢
      exact ih _ _ _ _ hf
  | sign μ ρ k ih =>
    simp only [tabC, failC] at hf ⊢
    by_cases hm : ρ = ρ0 ∨ ρ ∈ I
    · simp only [hm, ite_true, not_or, not_not] at hf ⊢
      rw [h j ρ μ hf.1]
      exact ih _ _ _ _ hf.2
    · simp only [hm, ite_false] at hf ⊢
      exact ih _ _ _ _ hf

/-- The table of the run with the retrying signer, when no first attempt fails. -/
theorem retry_tab (S : Sys Q C Rho Sg Msg Coin) (acc : (Q → C) → Rho → Msg → Sg → Prop)
    (R : ℕ) (ex : ℕ → Fin R → Coin) (G : Q → C) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho)
    (j : ℕ) (hf : ¬ failC S (acc G) G nk lvl D ρ0 a Tb I j) :
    tabC (retrySys S acc R ex) G nk lvl D ρ0 a Tb I j = tabC S G nk lvl D ρ0 a Tb I j :=
  tabC_retry S (retrySys S acc R ex) (acc G) G nk lvl D ρ0 rfl rfl
    (fun j ρ μ h => retry_first (acc G ρ μ) (S.signR G ρ μ) _ (by
      simpa only [retrySys, Fin.cons_zero] using h)) a Tb I j hf

/-- `fail_count` for systems whose coins are a function `em` of the coins counted. -/
theorem fail_count_map [Fintype Coin0] {m : ℕ} (sysOf : (Fin m → Coin0) → Sys Q C Rho Sg Msg Coin)
    (em : Coin0 → Coin) (d0 : Coin0) (ρs : ℕ → Rho) (step : Rho → Rho → Rho)
    (sg : Rho → Msg → Coin → Sg) (G : Q → C)
    (hρs : ∀ f, (sysOf f).ρs = ρs) (hstep : ∀ f, (sysOf f).step = step)
    (hsg : ∀ f, (sysOf f).signR G = sg) (hcs : ∀ f j, (sysOf f).cs j = em (str d0 m f j))
    (acc : Rho → Msg → Sg → Prop) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (pc : ℕ)
    (hp : ∀ ρ μ, (univ.filter fun c => ¬ acc ρ μ (sg ρ μ (em c))).card ≤ pc)
    (a : AdvC Q C Kx ι Rho Sg Msg) (hs : a.signs m) (Tb : Kx × ι → Option Rho) (I : List Rho) :
    (univ.filter fun f : Fin m → Coin0 => failC (sysOf f) acc G nk lvl D ρ0 a Tb I 0).card
        * Fintype.card Coin0 ≤ pc * m * Fintype.card Coin0 ^ m := by
  let s0 : (Fin m → Coin0) → Sys Q C Rho Sg Msg Coin0 := fun f =>
    { ρs := ρs
      cs := str d0 m f
      root := (sysOf f).root
      step := step
      ok := (sysOf f).ok
      φ := (sysOf f).φ
      signR := fun G' ρ μ c => (sysOf f).signR G' ρ μ (em c)
      signS := fun G' ρ μ c => (sysOf f).signS G' ρ μ (em c) }
  have h := fail_count s0 ρs step (fun ρ μ c => sg ρ μ (em c)) G (fun _ => rfl) (fun _ => rfl)
    (fun f => by
      show (fun ρ μ c => (sysOf f).signR G ρ μ (em c)) = _
      rw [hsg f])
    (fun f i => by simp [s0, str]) acc nk lvl D ρ0 pc hp a hs Tb I
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) h
  intro f hf
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  refine (failC_congr (sysOf f) (s0 f) acc G nk lvl D ρ0 (hρs f).symm (hstep f).symm
    (fun j ρ μ => ?_) a Tb I 0).mpr hf
  show (sysOf f).signR G ρ μ (em (str d0 m f j)) = _
  rw [hcs f j]

end sys

section pr

variable {Qh Ch' Q C Cn Sd K ιh E : Type} [Fintype Qh] [Fintype Ch'] [Nonempty Ch'] [Fintype Q]
  [Fintype C] [Nonempty C] [Fintype Cn] [Nonempty Cn] [Fintype Sd] [Nonempty Sd] [Fintype K]
  [Nonempty K] [Fintype ιh] [Fintype E] [Nonempty E]

theorem hardPr_or (W1 W2 : (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop)
    (xs : K → ιh → Qh) :
    hardPr (fun Gh G cn sd ys => W1 Gh G cn sd ys ∨ W2 Gh G cn sd ys) xs
      ≤ hardPr W1 xs + hardPr W2 xs := by
  unfold hardPr
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, filter_or]
  exact_mod_cast card_union_le _ _

theorem hardPr_mono (W1 W2 : (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop)
    (xs : K → ιh → Qh) (h : ∀ Gh G cn sd ys, W1 Gh G cn sd ys → W2 Gh G cn sd ys) :
    hardPr W1 xs ≤ hardPr W2 xs := by
  unfold hardPr
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact_mod_cast card_le_card fun p hp => by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact h _ _ _ _ _ hp

/-- Randomness the event does not read leaves its chance as it was. -/
theorem hardPr_fst (W : (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop)
    (xs : K → ιh → Qh) :
    hardPr (fun Gh G (cn : Cn × E) sd ys => W Gh G cn.1 sd ys) xs = hardPr W xs := by
  unfold hardPr
  let e : (Qh → Ch') × (((Q → C) × ((Cn × E) × Sd)) × K)
      ≃ ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K)) × E :=
    { toFun := fun p => ((p.1, ((p.2.1.1, (p.2.1.2.1.1, p.2.1.2.2)), p.2.2)), p.2.1.2.1.2)
      invFun := fun p => (p.1.1, ((p.1.2.1.1, ((p.1.2.1.2.1, p.2), p.1.2.1.2.2)), p.1.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : Fintype.card {p : (Qh → Ch') × (((Q → C) × ((Cn × E) × Sd)) × K) //
        W p.1 p.2.1.1 p.2.1.2.1.1 p.2.1.2.2 fun i => p.1 (xs p.2.2 i)}
      = Fintype.card {p : (Qh → Ch') × (((Q → C) × (Cn × Sd)) × K) //
          W p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 fun i => p.1 (xs p.2.2 i)} * Fintype.card E := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr ((e.subtypeEquiv
      (q := fun x : ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K)) × E =>
        W x.1.1 x.1.2.1.1 x.1.2.1.2.1 x.1.2.1.2.2 fun i => x.1.1 (xs x.1.2.2 i))
      (fun _ => Iff.rfl)).trans (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun p : (Qh → Ch') × (((Q → C) × (Cn × Sd)) × K) =>
          W p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 fun i => p.1 (xs p.2.2 i))))
  have h2 : Fintype.card ((Qh → Ch') × (((Q → C) × ((Cn × E) × Sd)) × K))
      = Fintype.card ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K)) * Fintype.card E := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  rw [h1, h2]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero)

/-- A bound on the coins for every hash, seed and κ is a bound on the chance. -/
theorem hardPr_coin (W : (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop)
    (xs : K → ιh → Qh) (c Bn : ℕ) (hc : 0 < c)
    (h : ∀ Gh G sd κ, (univ.filter fun cn : Cn => W Gh G cn sd fun i => Gh (xs κ i)).card * c
      ≤ Bn * Fintype.card Cn) :
    hardPr W xs ≤ (Bn : ℝ) / c := by
  unfold hardPr
  rw [Fintype.card_subtype]
  set s := (univ : Finset ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K))).filter fun p =>
    W p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 fun i => p.1 (xs p.2.2 i) with hs
  let f : (Qh → Ch') × (((Q → C) × (Cn × Sd)) × K) → (Qh → Ch') × (Q → C) × Sd × K :=
    fun p => (p.1, p.2.1.1, p.2.1.2.2, p.2.2)
  have hsum := card_eq_sum_card_fiberwise (s := s) (t := univ) (f := f) fun _ _ => mem_univ _
  have hfib : ∀ b : (Qh → Ch') × (Q → C) × Sd × K,
      (s.filter fun p => f p = b).card * c ≤ Bn * Fintype.card Cn := by
    intro b
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn (fun p => p.2.1.2.1) ?_ ?_))
      (h b.1 b.2.1 b.2.2.1 b.2.2.2)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      have hw := (mem_filter.mp hp1).2
      rw [← hp2]
      exact mem_filter.mpr ⟨mem_univ _, hw⟩
    · intro p hp p' hp' e
      have e1 : f p = f p' := ((mem_filter.mp hp).2).trans ((mem_filter.mp hp').2).symm
      simp only [f, Prod.mk.injEq] at e1
      obtain ⟨a1, a2, a3, a4⟩ := e1
      exact Prod.ext a1 (Prod.ext (Prod.ext a2 (Prod.ext e a3)) a4)
  have hmul : s.card * c
      ≤ Fintype.card ((Qh → Ch') × (Q → C) × Sd × K) * (Bn * Fintype.card Cn) := by
    rw [hsum, sum_mul]
    refine le_trans (sum_le_sum fun b _ => hfib b) ?_
    rw [sum_const, card_univ, smul_eq_mul]
  have hcard : Fintype.card ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K))
      = Fintype.card ((Qh → Ch') × (Q → C) × Sd × K) * Fintype.card Cn := by
    simp only [Fintype.card_prod]
    ring
  rw [hcard]
  have hB : (0 : ℝ) < Fintype.card ((Qh → Ch') × (Q → C) × Sd × K) := by
    exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < Fintype.card Cn := by exact_mod_cast Fintype.card_pos
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  push_cast
  rw [div_le_div_iff₀ (mul_pos hB hS) hcR]
  have hm : ((s.card * c : ℕ) : ℝ)
      ≤ ((Fintype.card ((Qh → Ch') × (Q → C) × Sd × K) * (Bn * Fintype.card Cn) : ℕ) : ℝ) :=
    by exact_mod_cast hmul
  push_cast at hm
  linarith [hm]

/-- An event of a game with extra randomness E which implies W or F of the game without it,
where at most Bn of every c coins give F. -/
theorem hardPr_retry (W' : (Qh → Ch') → (Q → C) → Cn × E → Sd → (ιh → Ch') → Prop)
    (W F : (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop) (xs : K → ιh → Qh)
    (h : ∀ Gh G cn sd ys, W' Gh G cn sd ys → W Gh G cn.1 sd ys ∨ F Gh G cn.1 sd ys)
    (c Bn : ℕ) (hc : 0 < c)
    (hF : ∀ Gh G sd κ, (univ.filter fun cn : Cn => F Gh G cn sd fun i => Gh (xs κ i)).card * c
      ≤ Bn * Fintype.card Cn) :
    hardPr W' xs ≤ hardPr W xs + (Bn : ℝ) / c := by
  refine le_trans (hardPr_mono W' _ xs h) ?_
  rw [hardPr_fst (E := E) (fun Gh G cn sd ys => W Gh G cn sd ys ∨ F Gh G cn sd ys) xs]
  exact le_trans (hardPr_or W F xs) (add_le_add le_rfl (hardPr_coin F xs c Bn hc hF))

end pr

end

#print axioms retry_run
#print axioms retry_tab
#print axioms hardPr_retry
