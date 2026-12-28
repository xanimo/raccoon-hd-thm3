/-
Public child derivation with the derivation hash keyed as the code keys it.

A node has a key κ, in the code its chain code and the identifier of its public key, and the
hash is asked at (κ, i) for an index i. `AdvC` asks that hash itself, where `AdvK` of Ckd.lean
names a path. `runC` samples it lazily: the first query at (κ, i) draws the next fresh tweak,
answers with it, and issues a handle, which is the answer added to the first of the account and
the handles issued whose key is κ and whose level is below D, and to the account when there is
none. Later queries at (κ, i) repeat the answer. Signatures and the forgery are under the
account or an issued handle, so a handle issued for a query at no node's key counts too.
`flatC` turns such an adversary into an `Adv` of Game.lean that keeps the table, `runC_flat`
says the two games are the same run, and `hd_kdf` is `hd_final2` for `runC`.

`InvC` says the account and the handles issued have distinct keys and that for every answer x
at (κ, i) and every node with key κ below level D, that node with x added was issued, which is
what a wallet walking a path from the account computes. `walk_inv` proves a run ends with it
unless a fresh child gets a key that was asked earlier or that the account or an earlier handle
has, and `walk_count` bounds those runs by (2N + 1)·m·N/|S| of the N-tuples of seeds.
-/
import Ckd

open Finset Classical

set_option linter.unusedSectionVars false

/-- An adversary against derivation by node key: it stops with a message, a handle and a
signature, asks the hash, asks the derivation hash at a key and an index, or asks for a
signature under a handle. -/
inductive AdvC (Q C Kx ι Rho Sg Msg : Type) : Type
  | done : Msg → Rho → Sg → AdvC Q C Kx ι Rho Sg Msg
  | hash : Q → (C → AdvC Q C Kx ι Rho Sg Msg) → AdvC Q C Kx ι Rho Sg Msg
  | kdf : Kx → ι → (Rho → AdvC Q C Kx ι Rho Sg Msg) → AdvC Q C Kx ι Rho Sg Msg
  | sign : Msg → Rho → (Option Sg → AdvC Q C Kx ι Rho Sg Msg) → AdvC Q C Kx ι Rho Sg Msg

section game
variable {Q C Kx ι Rho Sg Msg MsgB Coin : Type}

/-- The parent a query at κ gives a child to: the first of the account and the handles issued
with key κ and level below D, and the account when there is none. -/
noncomputable def parC (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (I : List Rho)
    (κ : Kx) : Rho :=
  ((ρ0 :: I).find? fun ρ => decide (nk ρ = κ ∧ lvl ρ < D)).getD ρ0

theorem parC_ok (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (hD : lvl ρ0 < D)
    (I : List Rho) (κ : Kx) : okD lvl D ρ0 I (parC nk lvl D ρ0 I κ) := by
  unfold parC
  cases h : (ρ0 :: I).find? fun ρ => decide (nk ρ = κ ∧ lvl ρ < D) with
  | none => exact ⟨Or.inl rfl, hD⟩
  | some ρ =>
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp only [decide_eq_true_eq] at h1
    exact ⟨List.mem_cons.mp h2, h1.2⟩

/-- The game with the derivation hash sampled lazily by node key and index. `Tb` holds the
answers so far and `I` the handles issued. -/
noncomputable def runC (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (nk : Rho → Kx)
    (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) :
    AdvC Q C Kx ι Rho Sg Msg → (Kx × ι → Option Rho) → List Rho → ℕ → List (Msg × Rho) →
      (Msg × Rho × Sg) × List Rho × List (Msg × Rho)
  | .done μ ρ σ, _, I, _, M => ((μ, ρ, σ), I, M)
  | .hash x k, Tb, I, j, M => runC S G nk lvl D ρ0 (k (G x)) Tb I j M
  | .kdf κ i k, Tb, I, j, M =>
    match Tb (κ, i) with
    | some x => runC S G nk lvl D ρ0 (k x) Tb I j M
    | none =>
      runC S G nk lvl D ρ0 (k (S.ρs I.length))
        (Function.update Tb (κ, i) (some (S.ρs I.length)))
        (S.step (parC nk lvl D ρ0 I κ) (S.ρs I.length) :: I) j M
  | .sign μ ρ k, Tb, I, j, M =>
    if ρ = ρ0 ∨ ρ ∈ I then
      runC S G nk lvl D ρ0 (k (some (S.signR G ρ μ (S.cs j)))) Tb I (j + 1) ((μ, ρ) :: M)
    else runC S G nk lvl D ρ0 (k none) Tb I j M

/-- The same adversary for the game of Game.lean: it keeps the table and the handles, names
the parent, and takes the parent off the child to get the hash's answer. -/
noncomputable def flatC (un : Rho → Rho → Rho) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) :
    AdvC Q C Kx ι Rho Sg Msg → (Kx × ι → Option Rho) → List Rho →
      Adv Q C Rho Sg Msg (Msg × Rho × Sg)
  | .done μ ρ σ, _, _ => .done (μ, ρ, σ)
  | .hash x k, Tb, I => .hash x fun c => flatC un nk lvl D ρ0 (k c) Tb I
  | .kdf κ i k, Tb, I =>
    match Tb (κ, i) with
    | some x => flatC un nk lvl D ρ0 (k x) Tb I
    | none =>
      .rand (parC nk lvl D ρ0 I κ) fun c =>
        flatC un nk lvl D ρ0 (k (un (parC nk lvl D ρ0 I κ) c))
          (Function.update Tb (κ, i) (some (un (parC nk lvl D ρ0 I κ) c))) (c :: I)
  | .sign μ ρ k, Tb, I => .sign μ ρ fun o => flatC un nk lvl D ρ0 (k o) Tb I

/-- The two games are one run. -/
theorem runC_flat (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (un : Rho → Rho → Rho)
    (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho)
    (hroot : S.root = ρ0) (hok : ∀ I par, S.ok I par ↔ okD lvl D ρ0 I par)
    (hD : lvl ρ0 < D) (hun : ∀ a b, un a (S.step a b) = b)
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (j : ℕ)
    (M : List (Msg × Rho)) :
    runReal S G (flatC un nk lvl D ρ0 a Tb I) I j M = runC S G nk lvl D ρ0 a Tb I j M := by
  induction a generalizing Tb I j M with
  | done μ ρ σ => rfl
  | hash x k ih =>
    simp only [flatC, runC, runReal]
    exact ih _ Tb I j M
  | kdf κ i k ih =>
    simp only [flatC, runC]
    cases h : Tb (κ, i) with
    | some x => exact ih _ Tb I j M
    | none =>
      have ho : S.ok I (parC nk lvl D ρ0 I κ) := (hok I _).mpr (parC_ok nk lvl D ρ0 hD I κ)
      simp only [runReal, ho, ↓reduceIte, Sys.child, hun]
      exact ih _ _ _ j M
  | sign μ ρ k ih =>
    simp only [flatC, runC, runReal, Sys.may, hroot]
    by_cases hi : ρ = ρ0 ∨ ρ ∈ I
    · simp only [hi, ↓reduceIte]
      exact ih _ Tb I (j + 1) ((μ, ρ) :: M)
    · simp only [hi, ↓reduceIte]
      exact ih _ Tb I j M

/-- At most m fresh queries to the derivation hash on any branch. -/
def AdvC.paths : AdvC Q C Kx ι Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hash _ k, m => ∀ c, (k c).paths m
  | .kdf _ _ _, 0 => False
  | .kdf _ _ k, m + 1 => ∀ ρ, (k ρ).paths m
  | .sign _ _ k, m => ∀ o, (k o).paths m

/-- At most q hash queries on any branch. -/
def AdvC.asks : AdvC Q C Kx ι Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hash _ _, 0 => False
  | .hash _ k, q + 1 => ∀ c, (k c).asks q
  | .kdf _ _ k, q => ∀ ρ, (k ρ).asks q
  | .sign _ _ k, q => ∀ o, (k o).asks q

/-- At most m signatures on any branch. -/
def AdvC.signs : AdvC Q C Kx ι Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hash _ k, m => ∀ c, (k c).signs m
  | .kdf _ _ k, m => ∀ ρ, (k ρ).signs m
  | .sign _ _ _, 0 => False
  | .sign _ _ k, m + 1 => ∀ o, (k o).signs m

/-- One tweak for each query to the derivation hash. -/
theorem flatC_fits (un : Rho → Rho → Rho) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho)
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (m : ℕ)
    (h : a.paths m) : (flatC un nk lvl D ρ0 a Tb I).fits m := by
  induction a generalizing Tb I m with
  | done μ ρ σ => trivial
  | hash x k ih =>
    simp only [flatC]
    exact fun c => ih c Tb I m (h c)
  | kdf κ i k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvC.paths])
    | succ m =>
      simp only [flatC]
      cases Tb (κ, i) with
      | some x => exact Adv.fits_succ _ _ (ih _ Tb I m (h _))
      | none => exact fun c => ih _ _ _ m (h _)
  | sign μ ρ k ih =>
    simp only [flatC]
    exact fun o => ih o Tb I m (h o)

theorem flatC_asks (un : Rho → Rho → Rho) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho)
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (q : ℕ)
    (h : a.asks q) : (flatC un nk lvl D ρ0 a Tb I).asks q := by
  induction a generalizing Tb I q with
  | done μ ρ σ => trivial
  | hash x k ih =>
    cases q with
    | zero => exact absurd h (by simp [AdvC.asks])
    | succ q =>
      simp only [flatC]
      exact fun c => ih c Tb I q (h c)
  | kdf κ i k ih =>
    simp only [flatC]
    cases Tb (κ, i) with
    | some x => exact ih _ Tb I q (h _)
    | none => exact fun c => ih _ _ _ q (h _)
  | sign μ ρ k ih =>
    simp only [flatC]
    exact fun o => ih o Tb I q (h o)

theorem flatC_signs (un : Rho → Rho → Rho) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho)
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (m : ℕ)
    (h : a.signs m) : (flatC un nk lvl D ρ0 a Tb I).signs m := by
  induction a generalizing Tb I m with
  | done μ ρ σ => trivial
  | hash x k ih =>
    simp only [flatC]
    exact fun c => ih c Tb I m (h c)
  | kdf κ i k ih =>
    simp only [flatC]
    cases Tb (κ, i) with
    | some x => exact ih _ Tb I m (h _)
    | none => exact fun c => ih _ _ _ m (h _)
  | sign μ ρ k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvC.signs])
    | succ m =>
      simp only [flatC]
      exact fun o => ih o Tb I m (h o)

end game

section collide
variable {Q C Kx ι Rho Sg Msg MsgB Coin : Type}

/-- The system of a run with the hash fixed, for `hitRun` over queries that are node keys. -/
def kSys (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) : Sys Kx Unit Rho Sg Msg Coin where
  ρs := S.ρs
  cs := S.cs
  root := S.root
  step := S.step
  ok := S.ok
  φ := fun _ => id
  signR := fun _ => S.signR G
  signS := fun _ => S.signR G

/-- The adversary with the hash answered by G, asking the key κ as a hash query before each
fresh query to the derivation hash, so that `hitRun` records κ. -/
noncomputable def colAdv (G : Q → C) (un : Rho → Rho → Rho) (nk : Rho → Kx) (lvl : Rho → ℕ)
    (D : ℕ) (ρ0 : Rho) :
    AdvC Q C Kx ι Rho Sg Msg → (Kx × ι → Option Rho) → List Rho →
      Adv Kx Unit Rho Sg Msg (Msg × Rho × Sg)
  | .done μ ρ σ, _, _ => .done (μ, ρ, σ)
  | .hash x k, Tb, I => colAdv G un nk lvl D ρ0 (k (G x)) Tb I
  | .kdf κ i k, Tb, I =>
    match Tb (κ, i) with
    | some x => colAdv G un nk lvl D ρ0 (k x) Tb I
    | none =>
      .hash κ fun _ => .rand (parC nk lvl D ρ0 I κ) fun c =>
        colAdv G un nk lvl D ρ0 (k (un (parC nk lvl D ρ0 I κ) c))
          (Function.update Tb (κ, i) (some (un (parC nk lvl D ρ0 I κ) c))) (c :: I)
  | .sign μ ρ k, Tb, I => .sign μ ρ fun o => colAdv G un nk lvl D ρ0 (k o) Tb I

/-- The table a run of `runC` ends with. -/
noncomputable def tabC (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (nk : Rho → Kx)
    (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) :
    AdvC Q C Kx ι Rho Sg Msg → (Kx × ι → Option Rho) → List Rho → ℕ → Kx × ι → Option Rho
  | .done _ _ _, Tb, _, _ => Tb
  | .hash x k, Tb, I, j => tabC S G nk lvl D ρ0 (k (G x)) Tb I j
  | .kdf κ i k, Tb, I, j =>
    match Tb (κ, i) with
    | some x => tabC S G nk lvl D ρ0 (k x) Tb I j
    | none =>
      tabC S G nk lvl D ρ0 (k (S.ρs I.length))
        (Function.update Tb (κ, i) (some (S.ρs I.length)))
        (S.step (parC nk lvl D ρ0 I κ) (S.ρs I.length) :: I) j
  | .sign μ ρ k, Tb, I, j =>
    if ρ = ρ0 ∨ ρ ∈ I then tabC S G nk lvl D ρ0 (k (some (S.signR G ρ μ (S.cs j)))) Tb I (j + 1)
    else tabC S G nk lvl D ρ0 (k none) Tb I j

/-- The keys asked are in V, the account and the handles issued have distinct keys, and for
every answer x at (κ, i) and every node ρ with key κ and level below D, the child of ρ with
tweak x was issued. -/
def InvC (S : Sys Q C Rho Sg Msg Coin) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho)
    (Tb : Kx × ι → Option Rho) (I : List Rho) (V : Finset Kx) : Prop :=
  (∀ κ i x, Tb (κ, i) = some x → κ ∈ V) ∧
  (∀ ρ ∈ ρ0 :: I, ∀ ρ' ∈ ρ0 :: I, nk ρ = nk ρ' → ρ = ρ') ∧
  (∀ κ i x, Tb (κ, i) = some x → ∀ ρ ∈ ρ0 :: I, nk ρ = κ → lvl ρ < D → S.step ρ x ∈ I)

theorem parC_eq (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (I : List Rho) (κ : Kx)
    (hinj : ∀ ρ ∈ ρ0 :: I, ∀ ρ' ∈ ρ0 :: I, nk ρ = nk ρ' → ρ = ρ')
    (ρ : Rho) (hρ : ρ ∈ ρ0 :: I) (hk : nk ρ = κ) (hl : lvl ρ < D) :
    parC nk lvl D ρ0 I κ = ρ := by
  unfold parC
  cases h : (ρ0 :: I).find? fun ρ => decide (nk ρ = κ ∧ lvl ρ < D) with
  | none =>
    have := List.find?_eq_none.mp h ρ hρ
    simp [hk, hl] at this
  | some ρ' =>
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp only [decide_eq_true_eq] at h1
    exact hinj ρ' h2 ρ hρ (h1.1.trans hk.symm)

/-- A run with no hit ends with the invariant: every child a wallet computes from the answers
of the derivation hash, starting at the account, is a handle the game issued. -/
theorem walk_inv (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (un : Rho → Rho → Rho)
    (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho)
    (hroot : S.root = ρ0) (hok : ∀ I par, S.ok I par ↔ okD lvl D ρ0 I par)
    (hD : lvl ρ0 < D) (hun : ∀ a b, un a (S.step a b) = b)
    (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (j : ℕ)
    (M : List (Msg × Rho)) (V : Finset Kx) (hI : InvC S nk lvl D ρ0 Tb I V)
    (hh : ¬ hitRun (kSys S G) (fun _ _ => ()) (S.signR G) nk (nk ρ0) id
      (colAdv G un nk lvl D ρ0 a Tb I) I j V) :
    ∃ V', InvC S nk lvl D ρ0 (tabC S G nk lvl D ρ0 a Tb I j)
      (runC S G nk lvl D ρ0 a Tb I j M).2.1 V' := by
  induction a generalizing Tb I j M V with
  | done μ ρ σ => exact ⟨V, hI⟩
  | hash x k ih =>
    simp only [colAdv] at hh
    simp only [runC, tabC]
    exact ih _ Tb I j M V hI hh
  | kdf κ i k ih =>
    simp only [runC, tabC]
    cases h : Tb (κ, i) with
    | some x =>
      simp only [colAdv, h] at hh
      exact ih x Tb I j M V hI hh
    | none =>
      have ho : (kSys (Kx := Kx) S G).ok I (parC nk lvl D ρ0 I κ) :=
        (hok I _).mpr (parC_ok nk lvl D ρ0 hD I κ)
      simp only [colAdv, h, hitRun, not_or, not_and] at hh
      obtain ⟨h1, h2⟩ := hh.1 ho
      obtain ⟨hv, ht, hn⟩ := h1
      have hc : (kSys (Kx := Kx) S G).child I (parC nk lvl D ρ0 I κ)
          = S.step (parC nk lvl D ρ0 I κ) (S.ρs I.length) := rfl
      rw [hc] at hv ht hn h2
      rw [hun] at h2
      have hfar : ∀ ρ ∈ ρ0 :: I,
          nk (S.step (parC nk lvl D ρ0 I κ) (S.ρs I.length)) ≠ nk ρ := by
        intro ρ hρ e
        rcases List.mem_cons.mp hρ with rfl | hρ
        · exact ht e
        · exact hn ⟨ρ, hρ, e⟩
      have hm : ∀ ρ, ρ ∈ ρ0 :: S.step (parC nk lvl D ρ0 I κ) (S.ρs I.length) :: I →
          ρ = S.step (parC nk lvl D ρ0 I κ) (S.ρs I.length) ∨ ρ ∈ ρ0 :: I := by
        intro ρ hρ
        simp only [List.mem_cons] at hρ ⊢
        tauto
      have hV : ∀ κ' i' y, Function.update Tb (κ, i) (some (S.ρs I.length)) (κ', i') = some y →
          κ' ∈ insert κ V := by
        intro κ' i' y hy
        by_cases e : (κ', i') = (κ, i)
        · have e1 : κ' = κ := (Prod.ext_iff.mp e).1
          rw [e1]
          exact Finset.mem_insert_self _ _
        · rw [Function.update_of_ne e] at hy
          exact Finset.mem_insert_of_mem (hI.1 κ' i' y hy)
      refine ih _ _ _ j M (insert κ V) ⟨hV, ?_, ?_⟩ h2
      · intro ρ hρ ρ' hρ' e
        rcases hm ρ hρ with rfl | hρ <;> rcases hm ρ' hρ' with rfl | hρ'
        · rfl
        · exact absurd e (hfar ρ' hρ')
        · exact absurd e.symm (hfar ρ hρ)
        · exact hI.2.1 ρ hρ ρ' hρ' e
      · intro κ' i' y hy ρ hρ hk hl
        rcases hm ρ hρ with rfl | hρ
        · exact absurd (hk ▸ hV κ' i' y hy) hv
        · by_cases e : (κ', i') = (κ, i)
          · have e1 : κ' = κ := (Prod.ext_iff.mp e).1
            have e2 : i' = i := (Prod.ext_iff.mp e).2
            rw [e1, e2, Function.update_self] at hy
            cases hy
            rw [e1] at hk
            rw [parC_eq nk lvl D ρ0 I κ hI.2.1 ρ hρ hk hl]
            exact List.mem_cons_self ..
          · rw [Function.update_of_ne e] at hy
            exact List.mem_cons_of_mem _ (hI.2.2 κ' i' y hy ρ hρ hk hl)
  | sign μ ρ k ih =>
    simp only [colAdv, hitRun, not_or, not_and] at hh
    simp only [runC, tabC]
    by_cases hi : ρ = ρ0 ∨ ρ ∈ I
    · have hi' : (kSys (Kx := Kx) S G).may I ρ := by
        show ρ = S.root ∨ ρ ∈ I
        rw [hroot]
        exact hi
      simp only [hi, ↓reduceIte]
      exact ih _ Tb I (j + 1) ((μ, ρ) :: M) V hI (hh.1 hi')
    · have hi' : ¬ (kSys (Kx := Kx) S G).may I ρ := by
        intro h
        have h' : ρ = S.root ∨ ρ ∈ I := h
        rw [hroot] at h'
        exact hi h'
      simp only [hi, ↓reduceIte]
      exact ih _ Tb I j M V hI (hh.2 hi')

end collide

section count
variable {Q C Kx ι Rho Sg Msg MsgB Coin S : Type}

theorem Adv.asks_succ {Q C Rho Sg Msg Out : Type} (a : Adv Q C Rho Sg Msg Out) (q : ℕ)
    (h : a.asks q) : a.asks (q + 1) := by
  induction a generalizing q with
  | done o => trivial
  | hash x k ih =>
    cases q with
    | zero => exact absurd h (by simp [Adv.asks])
    | succ q => exact fun c => ih c q (h c)
  | rand par k ih => exact fun ρ => ih ρ q (h ρ)
  | sign μ ρ k ih => exact fun o => ih o q (h o)

theorem colAdv_fits (G : Q → C) (un : Rho → Rho → Rho) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (m : ℕ)
    (h : a.paths m) : (colAdv G un nk lvl D ρ0 a Tb I).fits m := by
  induction a generalizing Tb I m with
  | done μ ρ σ => trivial
  | hash x k ih =>
    simp only [colAdv]
    exact ih _ Tb I m (h _)
  | kdf κ i k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvC.paths])
    | succ m =>
      simp only [colAdv]
      cases Tb (κ, i) with
      | some x => exact Adv.fits_succ _ _ (ih _ Tb I m (h _))
      | none => exact fun _ c => ih _ _ _ m (h _)
  | sign μ ρ k ih =>
    simp only [colAdv]
    exact fun o => ih o Tb I m (h o)

theorem colAdv_asks (G : Q → C) (un : Rho → Rho → Rho) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) (a : AdvC Q C Kx ι Rho Sg Msg) (Tb : Kx × ι → Option Rho) (I : List Rho) (m : ℕ)
    (h : a.paths m) : (colAdv G un nk lvl D ρ0 a Tb I).asks m := by
  induction a generalizing Tb I m with
  | done μ ρ σ => trivial
  | hash x k ih =>
    simp only [colAdv]
    exact ih _ Tb I m (h _)
  | kdf κ i k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvC.paths])
    | succ m =>
      simp only [colAdv]
      cases Tb (κ, i) with
      | some x => exact Adv.asks_succ _ _ (ih _ Tb I m (h _))
      | none => exact fun _ c => ih _ _ _ m (h _)
  | sign μ ρ k ih =>
    simp only [colAdv]
    exact fun o => ih o Tb I m (h o)

variable [Fintype S]

/-- Over N uniform seeds, with the hash and everything else fixed, the runs that do not end
with the invariant number at most (2N + 1)·m·N/|S| of all, for an adversary that asks the
derivation hash at most N times and at most m seeds to a node key under any one parent. -/
theorem walk_count (g : S → Rho) (N : ℕ) (sysOf : (Fin N → S) → Sys Q C Rho Sg Msg Coin)
    (step : Rho → Rho → Rho) (cs : ℕ → Coin) (G : Q → C) (sg : Rho → Msg → Coin → Sg)
    (un : Rho → Rho → Rho) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho)
    (hroot : ∀ f, (sysOf f).root = ρ0) (hstep : ∀ f, (sysOf f).step = step)
    (hok : ∀ f, (sysOf f).ok = okD lvl D ρ0) (hcs : ∀ f, (sysOf f).cs = cs)
    (hρ : ∀ f i (hi : i < N), (sysOf f).ρs i = g (f ⟨i, hi⟩))
    (hsg : ∀ f, (sysOf f).signR G = sg)
    (hD : lvl ρ0 < D) (hun : ∀ a b, un a (step a b) = b) (m : ℕ)
    (hm : ∀ par v, (Finset.univ.filter fun y : S => nk (step par (g y)) = v).card ≤ m)
    (x0 : S) (a : AdvC Q C Kx ι Rho Sg Msg) (hfit : a.paths N) :
    (Finset.univ.filter fun f : Fin N → S =>
        ¬ ∃ V', InvC (sysOf f) nk lvl D ρ0
          (tabC (sysOf f) G nk lvl D ρ0 a (fun _ => none) [] 0)
          (runC (sysOf f) G nk lvl D ρ0 a (fun _ => none) [] 0 []).2.1 V').card
        * Fintype.card S
      ≤ (N + N + 1) * m * N * Fintype.card S ^ N := by
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (hit_count g N (fun f => kSys (Kx := Kx) (sysOf f) G) ρ0 step (okD lvl D ρ0) cs
      hroot hstep hok hcs hρ (fun _ _ => ()) sg nk (nk ρ0) id m hm x0
      (colAdv G un nk lvl D ρ0 a (fun _ => none) []) N
      (colAdv_asks G un nk lvl D ρ0 a _ [] N hfit) (colAdv_fits G un nk lvl D ρ0 a _ [] N hfit))
  intro f hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra hh
  apply (Finset.mem_filter.mp hf).2
  rw [← hsg f] at hh
  exact walk_inv (sysOf f) G un nk lvl D ρ0 (hroot f) (fun I par => by rw [hok]) hD
    (fun a b => by rw [hstep]; exact hun a b) a _ [] 0 [] ∅ ⟨by simp, by simp, by simp⟩ hh

end count

section scheme
variable {R L M W Msg MsgB Rho Ch Kx ι S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- `runC_flat` for the scheme, from the empty table. -/
theorem runC_scheme (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Option M → MsgB) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M)
    (s' : Rho → L) (step : Rho → Rho → Rho) (un : Rho → Rho → Rho)
    (hun : ∀ a b, un a (step a b) = b) (nk : Rho → Kx) (lvl : Rho → ℕ) (D : ℕ)
    (hD : lvl ρ0 < D) (cs : ℕ → L × M) (n : ℕ) (f : Fin n → S) (G : M × MsgB × W → Ch)
    (a : AdvC (M × MsgB × W) Ch Kx ι Rho (R × L × W) Msg) :
    runC (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n f) G nk lvl D ρ0 a
        (fun _ => none) [] 0 []
      = runReal (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n f) G
        (flatC un nk lvl D ρ0 a (fun _ => none) []) [] 0 [] :=
  (runC_flat (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n f) G un nk lvl D
    ρ0 rfl (fun _ _ => Iff.rfl) hD hun a _ [] 0 []).symm

end scheme

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin Kx ι : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

open Polynomial in
/-- `hd_final2` for the game by node key, with every fresh tweak within bs and be. The
adversary asks the derivation hash at most n times. `nk key ρ` is the key of the node ρ. -/
theorem hd_kdf (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (lvl : Rho → ℕ) (D : ℕ)
    (un : Rho → Rho → Rho) (hun : ∀ a b, un a (step a b) = b) (hD : lvl ρ0 < D)
    (nk : MV q (Fin k × Fin N) → Rho → Kx)
    (hbs : 0 ≤ bs) (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP (step a b) = sP a + sP b) (heP : ∀ a b, eP (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0) (he0 : eP ρ0 = 0) (hlvl : ∀ a b, lvl (step a b) = lvl a + 1)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (aC : MV q (Fin k × Fin N) → AdvC (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch Kx ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hfit : ∀ key, (aC key).paths n) (hq : ∀ key, (aC key).asks qh)
    (hs : ∀ key, (aC key).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch) :
    (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A sP eP (t p.2.1.1) o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runC (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step (okD lvl D ρ0)
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (nk (t p.2.1.1)) lvl D ρ0
            (aC (t p.2.1.1)) (fun _ => none) [] 0 [])) : ℝ)
        / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              ((B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              + (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
              y.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flatC un (nk key) lvl D ρ0 (aC key) (fun _ => none) []) (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flatC un (nk key) lvl D ρ0 (aC key) (fun _ => none) []) (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flatC un (nk key) lvl D ρ0 (aC key) (fun _ => none) []) y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  have h := hd_final2 (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP step (okD lvl D ρ0) lvl D hbs hbe hsP heP hs0 he0 hlvl (fun _ _ ho => ho) γ c0 n ns qh m mc x0 (fun key => flatC un (nk key) lvl D ρ0 (aC key) (fun _ => none) []) hpk0 hm hmc (fun key => flatC_fits _ _ _ _ _ _ _ _ _ (hfit key)) (fun key => flatC_asks _ _ _ _ _ _ _ _ _ (hq key)) (fun key => flatC_signs _ _ _ _ _ _ _ _ _ (hs key)) e0 ht w0 hinj
  have h0 : (Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro y _ hy
    rcases hy with hy | hy
    · exact absurd hy (not_lt.mpr (hgood y).1)
    · exact absurd hy (not_lt.mpr (hgood y).2)
  have hz : (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
      / Fintype.card S = 0 := by
    rw [h0]; simp
  simp only [runC_scheme (un := un) (hun := hun) (hD := hD)]
  linarith [h, hz]

end final

#print axioms runC_flat
#print axioms hd_kdf
#print axioms walk_inv
#print axioms walk_count
