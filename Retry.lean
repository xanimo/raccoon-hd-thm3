/-
A signer that checks its signature and retries.

`failC`: some signature the run of `runC` gives fails `acc`. `runC_retry`: two systems that
differ in the signer and its coins, and agree on a signature whenever the first one's passes
`acc`, give the same run unless `failC`. `retry` signs with the first of R + 1 coins whose
signature passes, and `retry_first` is that agreement for it. `fail_count`: over m uniform
coins, with at most pc coins failing for any handle and message and at most m signatures,
`failC` holds on at most a pc·m/|Coin| fraction.
-/
import Kdf

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {Q C Kx ι Rho Sg Msg Coin Coin' : Type}

/-- Some signature the run gives fails `acc`. -/
def failC (S : Sys Q C Rho Sg Msg Coin) (acc : Rho → Msg → Sg → Prop) (G : Q → C)
    (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) :
    AdvC Q C Kx ι Rho Sg Msg → (Kx × ι → Option Rho) → List Rho → ℕ → Prop
  | .done _ _ _, _, _, _ => False
  | .hash x k, Tb, I, j => failC S acc G nk lvl D ρ0 (k (G x)) Tb I j
  | .kdf κ i k, Tb, I, j =>
    match Tb (κ, i) with
    | some x => failC S acc G nk lvl D ρ0 (k x) Tb I j
    | none =>
      failC S acc G nk lvl D ρ0 (k (S.ρs I.length))
        (Function.update Tb (κ, i) (some (S.ρs I.length)))
        (S.step (parC nk lvl D ρ0 I κ) (S.ρs I.length) :: I) j
  | .sign μ ρ k, Tb, I, j =>
    if ρ = ρ0 ∨ ρ ∈ I then
      ¬ acc ρ μ (S.signR G ρ μ (S.cs j))
        ∨ failC S acc G nk lvl D ρ0 (k (some (S.signR G ρ μ (S.cs j)))) Tb I (j + 1)
    else failC S acc G nk lvl D ρ0 (k none) Tb I j

theorem runC_retry (S : Sys Q C Rho Sg Msg Coin) (S' : Sys Q C Rho Sg Msg Coin')
    (acc : Rho → Msg → Sg → Prop) (G : Q → C) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) (hρ : S'.ρs = S.ρs) (hst : S'.step = S.step)
    (h : ∀ j ρ μ, acc ρ μ (S.signR G ρ μ (S.cs j))
      → S'.signR G ρ μ (S'.cs j) = S.signR G ρ μ (S.cs j))
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (j : ℕ)
    (M : List (Msg × Rho)) (hf : ¬ failC S acc G nk lvl D ρ0 a Tb I j) :
    runC S' G nk lvl D ρ0 a Tb I j M = runC S G nk lvl D ρ0 a Tb I j M := by
  induction a generalizing Tb I j M with
  | done μ ρ σ => rfl
  | hash x k ih =>
    simp only [runC, failC] at hf ⊢
    exact ih _ _ _ _ _ hf
  | kdf κ i k ih =>
    simp only [runC, failC] at hf ⊢
    cases hT : Tb (κ, i) with
    | some x =>
      simp only [hT] at hf ⊢
      exact ih _ _ _ _ _ hf
    | none =>
      simp only [hT, hρ, hst] at hf ⊢
      exact ih _ _ _ _ _ hf
  | sign μ ρ k ih =>
    simp only [runC, failC] at hf ⊢
    by_cases hm : ρ = ρ0 ∨ ρ ∈ I
    · simp only [hm, ite_true, not_or, not_not] at hf ⊢
      rw [h j ρ μ hf.1]
      exact ih _ _ _ _ _ hf.2
    · simp only [hm, ite_false] at hf ⊢
      exact ih _ _ _ _ _ hf

/-- Sign with the first of R + 1 coins whose signature passes, and with the first coin if
none does. -/
def retry {R : ℕ} (acc : Sg → Prop) (sg : Coin → Sg) (c : Fin (R + 1) → Coin) : Sg :=
  if h : ∃ i, acc (sg (c i)) then
    sg (c ((univ.filter fun i => acc (sg (c i))).min' (by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)))
  else sg (c 0)

theorem retry_first {R : ℕ} (acc : Sg → Prop) (sg : Coin → Sg) (c : Fin (R + 1) → Coin)
    (h0 : acc (sg (c 0))) : retry acc sg c = sg (c 0) := by
  unfold retry
  split_ifs with h
  · have e : ∀ hne, (univ.filter fun i : Fin (R + 1) => acc (sg (c i))).min' hne = 0 := fun hne =>
      le_antisymm (Finset.min'_le (univ.filter fun i : Fin (R + 1) => acc (sg (c i))) 0
        (mem_filter.mpr ⟨mem_univ _, h0⟩)) (Fin.zero_le _)
    rw [e]
  · rfl

theorem retry_acc {R : ℕ} (acc : Sg → Prop) (sg : Coin → Sg) (c : Fin (R + 1) → Coin)
    (h : ∃ i, acc (sg (c i))) : acc (retry acc sg c) := by
  unfold retry
  split_ifs
  exact (mem_filter.mp (Finset.min'_mem (univ.filter fun i : Fin (R + 1) => acc (sg (c i))) _)).2

/-- The run as an avoider of coins: before each signature it names the coins that fail. -/
def toAv [Fintype Coin] (ρs : ℕ → Rho) (step : Rho → Rho → Rho) (sg : Rho → Msg → Coin → Sg)
    (acc : Rho → Msg → Sg → Prop) (G : Q → C) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) : AdvC Q C Kx ι Rho Sg Msg → (Kx × ι → Option Rho) → List Rho → Avoid Coin
  | .done _ _ _, _, _ => .done
  | .hash x k, Tb, I => toAv ρs step sg acc G nk lvl D ρ0 (k (G x)) Tb I
  | .kdf κ i k, Tb, I =>
    match Tb (κ, i) with
    | some x => toAv ρs step sg acc G nk lvl D ρ0 (k x) Tb I
    | none =>
      toAv ρs step sg acc G nk lvl D ρ0 (k (ρs I.length))
        (Function.update Tb (κ, i) (some (ρs I.length)))
        (step (parC nk lvl D ρ0 I κ) (ρs I.length) :: I)
  | .sign μ ρ k, Tb, I =>
    if ρ = ρ0 ∨ ρ ∈ I then
      .next (univ.filter fun c => ¬ acc ρ μ (sg ρ μ c))
        (fun c => toAv ρs step sg acc G nk lvl D ρ0 (k (some (sg ρ μ c))) Tb I)
    else toAv ρs step sg acc G nk lvl D ρ0 (k none) Tb I

theorem toAv_le [Fintype Coin] (ρs : ℕ → Rho) (step : Rho → Rho → Rho)
    (sg : Rho → Msg → Coin → Sg) (acc : Rho → Msg → Sg → Prop) (G : Q → C) (nk : Rho → Kx)
    (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (pc : ℕ)
    (hp : ∀ ρ μ, (univ.filter fun c => ¬ acc ρ μ (sg ρ μ c)).card ≤ pc)
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) :
    (toAv ρs step sg acc G nk lvl D ρ0 a Tb I).le pc := by
  induction a generalizing Tb I with
  | done μ ρ σ => simp [toAv, Avoid.le]
  | hash x k ih =>
    simp only [toAv]
    exact ih _ _ _
  | kdf κ i k ih =>
    simp only [toAv]
    cases hT : Tb (κ, i) with
    | some x => exact ih _ _ _
    | none => exact ih _ _ _
  | sign μ ρ k ih =>
    simp only [toAv]
    by_cases hm : ρ = ρ0 ∨ ρ ∈ I
    · simp only [hm, ite_true, Avoid.le]
      exact ⟨hp ρ μ, fun c => ih _ _ _⟩
    · simp only [hm, ite_false]
      exact ih _ _ _

theorem fail_hit [Fintype Coin] (S : Sys Q C Rho Sg Msg Coin) (acc : Rho → Msg → Sg → Prop)
    (G : Q → C) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho)
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (j m m' : ℕ)
    (hs : a.signs m') (hm' : m' ≤ m) (c : Fin m → Coin) (hcs : ∀ i : Fin m, S.cs (j + i) = c i)
    (hf : failC S acc G nk lvl D ρ0 a Tb I j) :
    (toAv S.ρs S.step (S.signR G) acc G nk lvl D ρ0 a Tb I).hit m c := by
  induction a generalizing Tb I j m m' with
  | done μ ρ σ => simp [failC] at hf
  | hash x k ih =>
    simp only [failC, toAv, AdvC.signs] at hf hs ⊢
    exact ih _ _ _ _ _ _ (hs _) hm' c hcs hf
  | kdf κ i k ih =>
    simp only [failC, toAv, AdvC.signs] at hf hs ⊢
    cases hT : Tb (κ, i) with
    | some x =>
      simp only [hT] at hf ⊢
      exact ih _ _ _ _ _ _ (hs _) hm' c hcs hf
    | none =>
      simp only [hT] at hf ⊢
      exact ih _ _ _ _ _ _ (hs _) hm' c hcs hf
  | sign μ ρ k ih =>
    simp only [failC, toAv] at hf ⊢
    cases m' with
    | zero => simp [AdvC.signs] at hs
    | succ m' =>
      simp only [AdvC.signs] at hs
      by_cases hm : ρ = ρ0 ∨ ρ ∈ I
      · simp only [hm, ite_true] at hf ⊢
        cases m with
        | zero => omega
        | succ m =>
          have h0 : S.cs j = c 0 := by simpa using hcs 0
          simp only [Avoid.hit, mem_filter, mem_univ, true_and]
          rcases hf with hf | hf
          · left
            rw [← h0]
            exact hf
          · right
            rw [← h0]
            refine ih _ _ _ (j + 1) m m' (hs _) (by omega) (Fin.tail c) (fun i => ?_) hf
            have := hcs i.succ
            simp only [Fin.val_succ] at this
            rw [Fin.tail, ← this]
            congr 1
            omega
      · simp only [hm, ite_false] at hf ⊢
        exact ih _ _ _ j m m' (hs _) (by omega) c hcs hf

/-- Over m uniform coins the runs in which some signature fails `acc`. -/
theorem fail_count [Fintype Coin] {m : ℕ} (sysOf : (Fin m → Coin) → Sys Q C Rho Sg Msg Coin)
    (ρs : ℕ → Rho) (step : Rho → Rho → Rho) (sg : Rho → Msg → Coin → Sg) (G : Q → C)
    (hρs : ∀ f, (sysOf f).ρs = ρs) (hstep : ∀ f, (sysOf f).step = step)
    (hsg : ∀ f, (sysOf f).signR G = sg) (hcs : ∀ f (i : Fin m), (sysOf f).cs i = f i)
    (acc : Rho → Msg → Sg → Prop) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (pc : ℕ)
    (hp : ∀ ρ μ, (univ.filter fun c => ¬ acc ρ μ (sg ρ μ c)).card ≤ pc)
    (a : AdvC Q C Kx ι Rho Sg Msg) (hs : a.signs m) (Tb : Kx × ι → Option Rho) (I : List Rho) :
    (univ.filter fun f : Fin m → Coin => failC (sysOf f) acc G nk lvl D ρ0 a Tb I 0).card
        * Fintype.card Coin ≤ pc * m * Fintype.card Coin ^ m := by
  have hc := avoid_count (toAv ρs step sg acc G nk lvl D ρ0 a Tb I) pc m
    (toAv_le ρs step sg acc G nk lvl D ρ0 pc hp a Tb I)
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) hc
  intro f hf
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  have h := fail_hit (sysOf f) acc G nk lvl D ρ0 a Tb I 0 m m hs le_rfl f
    (fun i => by rw [zero_add]; exact hcs f i) hf
  rw [hρs, hstep, hsg] at h
  exact h

end

#print axioms runC_retry
#print axioms fail_count
