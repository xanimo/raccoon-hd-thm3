/-
`hard_seed` joined to `hd_kdf`: the account is a hardened child of a seed node.

`AdvH` is `AdvC` that also asks the hardened hash, at any time. `rsv Gh a` is the `AdvC` that
a makes when Gh answers those queries, and `runT` is the game of `runC` as a tree that only
asks the hardened hash, so `runT_trF` says the tree run with Gh is `runC` on `rsv Gh a`.
`hard_runs`: a game that is such a tree, given the hash at the points of a uniform secret κ,
is won at most q/|K| more often than the game given uniform values there and played against
one fixed table Gh0.
-/
import Hard
import Kdf

open Finset Classical

set_option linter.unusedSectionVars false

/-- `AdvC` with queries to the hardened hash. -/
inductive AdvH (Qh Ch' Q C Kx ι Rho Sg Msg : Type) : Type
  | done : Msg → Rho → Sg → AdvH Qh Ch' Q C Kx ι Rho Sg Msg
  | hard : Qh → (Ch' → AdvH Qh Ch' Q C Kx ι Rho Sg Msg) → AdvH Qh Ch' Q C Kx ι Rho Sg Msg
  | hash : Q → (C → AdvH Qh Ch' Q C Kx ι Rho Sg Msg) → AdvH Qh Ch' Q C Kx ι Rho Sg Msg
  | kdf : Kx → ι → (Rho → AdvH Qh Ch' Q C Kx ι Rho Sg Msg) → AdvH Qh Ch' Q C Kx ι Rho Sg Msg
  | sign : Msg → Rho → (Option Sg → AdvH Qh Ch' Q C Kx ι Rho Sg Msg) →
      AdvH Qh Ch' Q C Kx ι Rho Sg Msg

section tree
variable {Qh Ch' Q C Kx ι Rho Sg Msg MsgB Coin Out : Type}

/-- The adversary with the hardened hash answered by Gh. -/
def rsv (Gh : Qh → Ch') : AdvH Qh Ch' Q C Kx ι Rho Sg Msg → AdvC Q C Kx ι Rho Sg Msg
  | .done μ ρ σ => .done μ ρ σ
  | .hard x k => rsv Gh (k (Gh x))
  | .hash x k => .hash x fun c => rsv Gh (k c)
  | .kdf κ i k => .kdf κ i fun r => rsv Gh (k r)
  | .sign μ ρ k => .sign μ ρ fun o => rsv Gh (k o)

/-- At most m queries to the hardened hash on any branch. -/
def AdvH.hards : AdvH Qh Ch' Q C Kx ι Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hard _ _, 0 => False
  | .hard _ k, m + 1 => ∀ c, (k c).hards m
  | .hash _ k, m => ∀ c, (k c).hards m
  | .kdf _ _ k, m => ∀ r, (k r).hards m
  | .sign _ _ k, m => ∀ o, (k o).hards m

/-- The game of `runC` as a tree that asks the hardened hash, with `fin` of the result. -/
noncomputable def runT (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (nk : Rho → Kx)
    (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (fin : (Msg × Rho × Sg) × List Rho × List (Msg × Rho) → Out)
      :
    AdvH Qh Ch' Q C Kx ι Rho Sg Msg → (Kx × ι → Option Rho) → List Rho → ℕ → List (Msg × Rho) →
      HA Qh Ch' Out
  | .done μ ρ σ, _, I, _, M => .done (fin ((μ, ρ, σ), I, M))
  | .hard x k, Tb, I, j, M => .ask x fun c => runT S G nk lvl D ρ0 fin (k c) Tb I j M
  | .hash x k, Tb, I, j, M => runT S G nk lvl D ρ0 fin (k (G x)) Tb I j M
  | .kdf κ i k, Tb, I, j, M =>
    match Tb (κ, i) with
    | some x => runT S G nk lvl D ρ0 fin (k x) Tb I j M
    | none =>
      runT S G nk lvl D ρ0 fin (k (S.ρs I.length))
        (Function.update Tb (κ, i) (some (S.ρs I.length)))
        (S.step (parC nk lvl D ρ0 I κ) (S.ρs I.length) :: I) j M
  | .sign μ ρ k, Tb, I, j, M =>
    if ρ = ρ0 ∨ ρ ∈ I then
      runT S G nk lvl D ρ0 fin (k (some (S.signR G ρ μ (S.cs j)))) Tb I (j + 1) ((μ, ρ) :: M)
    else runT S G nk lvl D ρ0 fin (k none) Tb I j M

/-- The tree run with Gh is `runC` on the resolved adversary. -/
theorem runT_trF (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (nk : Rho → Kx)
    (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (fin : (Msg × Rho × Sg) × List Rho × List (Msg × Rho) → Out)
    (Gh : Qh → Ch') (a : AdvH Qh Ch' Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho)
    (I : List Rho) (j : ℕ) (M : List (Msg × Rho)) :
    ((runT S G nk lvl D ρ0 fin a Tb I j M).trF Gh).2
      = fin (runC S G nk lvl D ρ0 (rsv Gh a) Tb I j M) := by
  induction a generalizing Tb I j M with
  | done μ ρ σ => rfl
  | hard x k ih =>
    simp only [runT, HA.trF, rsv]
    exact ih _ Tb I j M
  | hash x k ih =>
    simp only [runT, rsv, runC]
    exact ih _ Tb I j M
  | kdf κ i k ih =>
    simp only [runT, rsv, runC]
    cases h : Tb (κ, i) with
    | some x => exact ih _ Tb I j M
    | none => exact ih _ _ _ j M
  | sign μ ρ k ih =>
    simp only [runT, rsv, runC]
    by_cases hi : ρ = ρ0 ∨ ρ ∈ I
    · simp only [hi, ↓reduceIte]
      exact ih _ Tb I (j + 1) ((μ, ρ) :: M)
    · simp only [hi, ↓reduceIte]
      exact ih _ Tb I j M

theorem runT_fits (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (nk : Rho → Kx)
    (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (fin : (Msg × Rho × Sg) × List Rho × List (Msg × Rho) → Out)
    (a : AdvH Qh Ch' Q C Kx ι Rho Sg Msg) (m : ℕ) (ha : a.hards m)
    (Tb : Kx × ι → Option Rho) (I : List Rho) (j : ℕ) (M : List (Msg × Rho)) :
    (runT S G nk lvl D ρ0 fin a Tb I j M).fitsQ m := by
  induction a generalizing Tb I j M m with
  | done μ ρ σ => trivial
  | hard x k ih =>
    cases m with
    | zero => exact ha.elim
    | succ m => exact fun c => ih c m (ha c) Tb I j M
  | hash x k ih =>
    simp only [runT]
    exact ih _ m (ha _) Tb I j M
  | kdf κ i k ih =>
    simp only [runT]
    cases h : Tb (κ, i) with
    | some x => exact ih _ m (ha _) Tb I j M
    | none => exact ih _ m (ha _) _ _ j M
  | sign μ ρ k ih =>
    simp only [runT]
    by_cases hi : ρ = ρ0 ∨ ρ ∈ I
    · simp only [hi, ↓reduceIte]
      exact ih _ m (ha _) Tb I (j + 1) ((μ, ρ) :: M)
    · simp only [hi, ↓reduceIte]
      exact ih _ m (ha _) Tb I j M

end tree

noncomputable section

section runs
variable {Qh Ch' Q C Cn Sd K ιh : Type} [Fintype Qh] [Fintype Ch'] [Nonempty Ch'] [Fintype Q]
  [Fintype C] [Nonempty C] [Fintype Cn] [Nonempty Cn] [Fintype Sd] [Nonempty Sd] [Fintype K]
  [Nonempty K] [Fintype ιh]

/-- A game that is a tree over the hardened hash, real against ideal with one fixed table. -/
theorem hard_runs (xs : K → ιh → Qh) (hx : ∀ κ, Function.Injective (xs κ))
    (hpt : ∀ κ κ' i j, xs κ i = xs κ' j → κ = κ')
    (b : (Q → C) × (Cn × Sd) → (ιh → Ch') → HA Qh Ch' Prop) (qH : ℕ)
    (hq : ∀ ω' ys, (b ω' ys).fitsQ qH) :
    ∃ Gh0 : Qh → Ch',
      (Fintype.card {p : (Qh → Ch') × (((Q → C) × (Cn × Sd)) × K) //
          ((b p.2.1 fun i => p.1 (xs p.2.2 i)).trF p.1).2} : ℝ)
        / Fintype.card ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K))
      ≤ (countRuns (fun p : (Q → C) × (((ιh → Ch') × Cn) × Sd) =>
          ((b (p.1, (p.2.1.2, p.2.2)) p.2.1.1).trF Gh0).2) : ℝ)
          / allRuns Q C (((ιh → Ch') × Cn) × Sd)
        + (qH : ℝ) / Fintype.card K := by
  let f : (Qh → Ch') → ℕ := fun Gh =>
    (univ.filter fun p : (Q → C) × (((ιh → Ch') × Cn) × Sd) =>
      ((b (p.1, (p.2.1.2, p.2.2)) p.2.1.1).trF Gh).2).card
  obtain ⟨Gh0, -, hmax⟩ := exists_max_image (univ : Finset (Qh → Ch')) f univ_nonempty
  refine ⟨Gh0, ?_⟩
  have hs := hard_seed (Ω' := (Q → C) × (Cn × Sd)) (fun κ _ => xs κ) (fun κ _ => hx κ)
    (fun _ => hpt) b (fun _ o => o) qH hq
  have e : {p : (Qh → Ch') × ((((Q → C) × (Cn × Sd)) × K) × (ιh → Ch')) //
        ((b p.2.1.1 p.2.2).trF p.1).2}
      ≃ {p : (Qh → Ch') × (K × ((Q → C) × (((ιh → Ch') × Cn) × Sd))) //
        ((b (p.2.2.1, (p.2.2.2.1.2, p.2.2.2.2)) p.2.2.2.1.1).trF p.1).2} :=
    { toFun := fun p =>
        ⟨(p.1.1, (p.1.2.1.2, (p.1.2.1.1.1, ((p.1.2.2, p.1.2.1.1.2.1), p.1.2.1.1.2.2)))), p.2⟩
      invFun := fun p =>
        ⟨(p.1.1, (((p.1.2.2.1, (p.1.2.2.2.1.2, p.1.2.2.2.2)), p.1.2.1), p.1.2.2.2.1.1)), p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hf := fiber_count (Q := Qh) (C := Ch') (Ω' := K)
    (T := (Q → C) × (((ιh → Ch') × Cn) × Sd))
    (fun p => ((b (p.2.2.1, (p.2.2.2.1.2, p.2.2.2.2)) p.2.2.2.1.1).trF p.1).2) (f Gh0) 1
    (fun G _ => by
      rw [mul_one]
      exact hmax G (mem_univ _))
  rw [mul_one] at hf
  rw [Fintype.card_congr e] at hs
  have hn := hs.trans (Nat.add_le_add_right hf _)
  have e0 : countRuns (fun p : (Q → C) × (((ιh → Ch') × Cn) × Sd) =>
      ((b (p.1, (p.2.1.2, p.2.2)) p.2.1.1).trF Gh0).2) = f Gh0 := by
    unfold countRuns
    exact Fintype.card_of_subtype _ fun p => by simp
  rw [e0]
  unfold allRuns
  simp only [Fintype.card_prod] at hn ⊢
  set r := Fintype.card {p : (Qh → Ch') × (((Q → C) × (Cn × Sd)) × K) //
    ((b p.2.1 fun i => p.1 (xs p.2.2 i)).trF p.1).2} with hr
  have hnr : (r : ℝ) * (Fintype.card (ιh → Ch') : ℝ)
      ≤ (Fintype.card (Qh → Ch') : ℝ) * (Fintype.card K : ℝ) * (f Gh0 : ℝ)
        + (Fintype.card (Qh → Ch') : ℝ) * ((Fintype.card (Q → C) : ℝ)
          * ((Fintype.card Cn : ℝ) * (Fintype.card Sd : ℝ)) * (Fintype.card (ιh → Ch') : ℝ))
          * (qH : ℝ) := by exact_mod_cast hn
  have p1 : (0 : ℝ) < Fintype.card (Qh → Ch') := by exact_mod_cast Fintype.card_pos
  have p2 : (0 : ℝ) < Fintype.card (Q → C) := by exact_mod_cast Fintype.card_pos
  have p3 : (0 : ℝ) < Fintype.card Cn := by exact_mod_cast Fintype.card_pos
  have p4 : (0 : ℝ) < Fintype.card Sd := by exact_mod_cast Fintype.card_pos
  have p5 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have p6 : (0 : ℝ) < Fintype.card (ιh → Ch') := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hnr (by positivity :
    (0 : ℝ) ≤ (Fintype.card (Q → C) : ℝ) * ((Fintype.card Cn : ℝ) * (Fintype.card Sd : ℝ))
      * (Fintype.card K : ℝ))
  linarith [hm]

/-- The chance of W when the account material is the hardened hash at the points of κ. -/
def hardPr (W : (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop) (xs : K → ιh → Qh) : ℝ :=
  (Fintype.card {p : (Qh → Ch') × (((Q → C) × (Cn × Sd)) × K) //
      W p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 fun i => p.1 (xs p.2.2 i)} : ℝ)
    / Fintype.card ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K))

/-- `hard_runs` for an event W that a tree over the hardened hash decides. -/
theorem hard_game (xs : K → ιh → Qh) (hx : ∀ κ, Function.Injective (xs κ))
    (hpt : ∀ κ κ' i j, xs κ i = xs κ' j → κ = κ')
    (W : (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop)
    (b : (Q → C) → Cn → Sd → (ιh → Ch') → HA Qh Ch' Prop)
    (hW : ∀ Gh G cn sd ys, ((b G cn sd ys).trF Gh).2 = W Gh G cn sd ys) (qH : ℕ)
    (hq : ∀ G cn sd ys, (b G cn sd ys).fitsQ qH) :
    ∃ Gh0 : Qh → Ch',
      hardPr W xs
        ≤ (countRuns (fun p : (Q → C) × (((ιh → Ch') × Cn) × Sd) =>
            W Gh0 p.1 p.2.1.2 p.2.2 p.2.1.1) : ℝ) / allRuns Q C (((ιh → Ch') × Cn) × Sd)
          + (qH : ℝ) / Fintype.card K := by
  obtain ⟨Gh0, h⟩ := hard_runs xs hx hpt (fun ω' ys => b ω'.1 ω'.2.1 ω'.2.2 ys) qH
    (fun ω' ys => hq _ _ _ _)
  simp only [hW] at h
  exact ⟨Gh0, h⟩

end runs

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch S Coin Kx ι : Type} [Fintype S] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty S]
  {Qh Ch' K ιh : Type} [Fintype Qh] [Fintype Ch'] [Nonempty Ch'] [Fintype K] [Nonempty K]
  [Fintype ιh]

open Polynomial in
/-- `hd_kdf` for an account whose material is the hardened hash at the points `xs κ` of a
uniform secret κ, against an adversary that asks that hash qH times. Gh0 is a fixed table. -/
theorem hd_kdf_hard (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : (ιh → Ch') → MV q (Fin k × Fin N)) (sk : (ιh → Ch') → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (lvl : Rho → ℕ) (D : ℕ)
    (un : Rho → Rho → Rho) (hun : ∀ a b, un a (step a b) = b) (hD : lvl ρ0 < D)
    (nk : MV q (Fin k × Fin N) → Rho → Kx)
    (hbs : 0 ≤ bs) (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP (step a b) = sP a + sP b) (heP : ∀ a b, eP (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0) (he0 : eP ρ0 = 0) (hlvl : ∀ a b, lvl (step a b) = lvl a + 1)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (aH : MV q (Fin k × Fin N) → AdvH Qh Ch' (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin
      N))
      Ch Kx ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hfit : ∀ Gh key, (rsv Gh (aH key)).paths n) (hq : ∀ Gh key, (rsv Gh (aH key)).asks qh)
    (hs : ∀ Gh key, (rsv Gh (aH key)).signs ns) (qH : ℕ) (hqH : ∀ key, (aH key).hards qH)
    (xs : K → ιh → Qh) (hx : ∀ κ, Function.Injective (xs κ))
    (hpt : ∀ κ κ' i j, xs κ i = xs κ' j → κ = κ')
    (e0 : (ιh → Ch') → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch) :
    ∃ Gh0 : Qh → Ch',
    hardPr (K := K) (fun (Gh : Qh → Ch') (G : MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin
      N) → Ch)
        (cn : Fin ns → Coin) (sd : Fin n → S) (ys : ιh → Ch') =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A sP eP (t ys) o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t ys) (sk ys) ρ0 (pkU A sP eP (t ys))
            sP step (okD lvl D ρ0)
            (fun i => γ (str c0 ns cn i)) n sd) G (nk (t ys)) lvl D ρ0
            (rsv Gh (aH (t ys))) (fun _ => none) [] 0 [])) xs
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × (((ιh → Ch') × (Fin n → S)) ×
            (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              ((B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              + (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
              y.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key =>
              flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) (qh + ns + 1)
                y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × (((ιh → Ch') × (Fin n → S)) × (Fin ns →
              Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin
          N) ⊕ Fin ns) → Ch) × (((ιh → Ch') × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key =>
              flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) (t y.1.2.1.1)
                ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) →
            Ch) × (((ιh → Ch') × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin
            N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × (((ιh → Ch') × (Fin n → S)) × (Fin ns →
              Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key =>
              flatC un (nk key) lvl D ρ0 (rsv Gh0 (aH key)) (fun _ => none) []) y.1.2.1 ((y.1.1,
                y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) →
            Ch) × (MV q (Fin k × Fin N) × (((ιh → Ch') × (Fin n → S)) × (Fin ns → Coin)))) × (Fin
              ns → Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S
        + (qH : ℝ) / Fintype.card K := by
  have : Nonempty Coin := ⟨c0⟩
  obtain ⟨Gh0, h⟩ := hard_game (K := K) xs hx hpt _
    (fun (G : MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
        (cn : Fin ns → Coin) (sd : Fin n → S) (ys : ιh → Ch') =>
          (runT (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t ys) (sk ys) ρ0 (pkU A sP eP (t ys))
            sP step (okD lvl D ρ0)
            (fun i => γ (str c0 ns cn i)) n sd) G (nk (t ys)) lvl D ρ0
            (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A sP eP (t ys) o.1.2.1) (enc o.1.1 none) o.1.2.2)
            (aH (t ys)) (fun _ => none) [] 0 []))
    (fun Gh G cn sd ys => runT_trF _ _ _ _ _ _ _ Gh _ _ _ _ _) qH
    (fun G cn sd ys => runT_fits _ _ _ _ _ _ _ _ _ (hqH _) _ _ _ _)
  exact ⟨Gh0, h.trans (add_le_add (hd_kdf (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw
    enc henc ρ0 t sk sP eP step lvl D un hun hD nk hbs hbe hsP heP hs0 he0 hlvl γ c0 n ns qh m mc
    x0 (fun key => rsv Gh0 (aH key)) hgood hpk0 hm hmc (hfit Gh0) (hq Gh0) (hs Gh0) e0 ht w0
    hinj) le_rfl)⟩

end final

end

#print axioms hard_runs
#print axioms hd_kdf_hard
