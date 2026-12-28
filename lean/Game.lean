/-
The identical-until-bad step of the reduction, with the adversary as an interaction tree, for
tweaks that chain: a call for a tweak names a parent, and the child is the parent with the next
fresh tweak added.

The state of a run is the list I of handles issued so far. A signature is made under the
account's handle `root` or a handle in I. The reduction answers a hash query x
with H (φ I x), where φ I redirects the keys of the handles in I. The real game answers with one
fixed oracle. `ident` says the two runs are the same run when the real oracle is H ∘ φ F for F
the handles the real run ends with, unless a query is redirected differently at the time it is
made than at the end. `until_bad` turns that into the counting inequality
real wins ≤ reduction wins + bad runs + runs where φ F is not injective + runs outside `good`,
where `good` is where the two signers are known to agree.
-/
import Mathlib

open Classical

/-- An adversary: it stops, asks the hash, asks for a child of a handle, or asks for a
signature. -/
inductive Adv (Q C Rho Sg Msg Out : Type) : Type
  | done : Out → Adv Q C Rho Sg Msg Out
  | hash : Q → (C → Adv Q C Rho Sg Msg Out) → Adv Q C Rho Sg Msg Out
  | rand : Rho → (Rho → Adv Q C Rho Sg Msg Out) → Adv Q C Rho Sg Msg Out
  | sign : Msg → Rho → (Option Sg → Adv Q C Rho Sg Msg Out) → Adv Q C Rho Sg Msg Out

/-- The randomness of one run apart from the oracle, and the two ways a signature is made. -/
structure Sys (Q C Rho Sg Msg Coin : Type) where
  /-- the fresh tweaks, in order -/
  ρs : ℕ → Rho
  /-- the signer's coins, in order -/
  cs : ℕ → Coin
  /-- the handle of the account key -/
  root : Rho
  /-- a parent with a fresh tweak added -/
  step : Rho → Rho → Rho
  /-- whether a handle may be a parent, given the handles issued -/
  ok : List Rho → Rho → Prop
  /-- where a hash query goes, given the handles issued -/
  φ : List Rho → Q → Q
  /-- Sign(sk_ρ, μ) with an oracle and coins -/
  signR : (Q → C) → Rho → Msg → Coin → Sg
  /-- the reduction's answer, from the base signer with oracle H -/
  signS : (Q → C) → Rho → Msg → Coin → Sg

variable {Q C Rho Sg Msg Out Coin : Type}

/-- The child the next call for a tweak gives under a parent. -/
def Sys.child (S : Sys Q C Rho Sg Msg Coin) (I : List Rho) (par : Rho) : Rho :=
  S.step par (S.ρs I.length)

/-- A handle that may sign: the account's or an issued one. -/
def Sys.may (S : Sys Q C Rho Sg Msg Coin) (I : List Rho) (ρ : Rho) : Prop :=
  ρ = S.root ∨ ρ ∈ I

/-- The UF-CMA-HRK game with oracle G. State: handles issued, signatures made, the message and
handle of each signature. -/
noncomputable def runReal (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) :
    Adv Q C Rho Sg Msg Out → List Rho → ℕ → List (Msg × Rho) → Out × List Rho × List (Msg × Rho)
  | .done o, I, _, M => (o, I, M)
  | .hash x k, I, j, M => runReal S G (k (G x)) I j M
  | .rand par k, I, j, M =>
    if S.ok I par then runReal S G (k (S.child I par)) (S.child I par :: I) j M
    else runReal S G (k par) I j M
  | .sign μ ρ k, I, j, M =>
    if S.may I ρ then runReal S G (k (some (S.signR G ρ μ (S.cs j)))) I (j + 1) ((μ, ρ) :: M)
    else runReal S G (k none) I j M

/-- The reduction's run inside the base game with oracle H. -/
noncomputable def runSim (S : Sys Q C Rho Sg Msg Coin) (H : Q → C) :
    Adv Q C Rho Sg Msg Out → List Rho → ℕ → List (Msg × Rho) → Out × List Rho × List (Msg × Rho)
  | .done o, I, _, M => (o, I, M)
  | .hash x k, I, j, M => runSim S H (k (H (S.φ I x))) I j M
  | .rand par k, I, j, M =>
    if S.ok I par then runSim S H (k (S.child I par)) (S.child I par :: I) j M
    else runSim S H (k par) I j M
  | .sign μ ρ k, I, j, M =>
    if S.may I ρ then runSim S H (k (some (S.signS H ρ μ (S.cs j)))) I (j + 1) ((μ, ρ) :: M)
    else runSim S H (k none) I j M

/-- A real run is bad for F if a hash query is redirected differently when made than with the
handles F. -/
def bad (S : Sys Q C Rho Sg Msg Coin) (F : List Rho) (G : Q → C) :
    Adv Q C Rho Sg Msg Out → List Rho → ℕ → List (Msg × Rho) → Prop
  | .done _, _, _, _ => False
  | .hash x k, I, j, M => S.φ I x ≠ S.φ F x ∨ bad S F G (k (G x)) I j M
  | .rand par k, I, j, M =>
    (S.ok I par ∧ bad S F G (k (S.child I par)) (S.child I par :: I) j M)
    ∨ (¬ S.ok I par ∧ bad S F G (k par) I j M)
  | .sign μ ρ k, I, j, M =>
    (S.may I ρ ∧ bad S F G (k (some (S.signR G ρ μ (S.cs j)))) I (j + 1) ((μ, ρ) :: M))
    ∨ (¬ S.may I ρ ∧ bad S F G (k none) I j M)

/-- The handles a real run ends with. -/
noncomputable def fin (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (a : Adv Q C Rho Sg Msg Out) :
    List Rho := (runReal S G a [] 0 []).2.1

/-- A run keeps the handles it starts with. -/
theorem runReal_sub (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (a : Adv Q C Rho Sg Msg Out)
    (I : List Rho) (j : ℕ) (M : List (Msg × Rho)) (ρ : Rho) (h : ρ ∈ I) :
    ρ ∈ (runReal S G a I j M).2.1 := by
  induction a generalizing I j M with
  | done o => exact h
  | hash x k ih => exact ih _ I j M h
  | rand par k ih =>
    simp only [runReal]
    split_ifs
    · exact ih _ _ j M (List.mem_cons_of_mem _ h)
    · exact ih _ I j M h
  | sign μ ρ' k ih =>
    simp only [runReal]
    split_ifs
    · exact ih _ I (j + 1) _ h
    · exact ih _ I j M h

/-- The handles a run ends with are those it starts with and new ones in front. -/
theorem runReal_suffix (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (a : Adv Q C Rho Sg Msg Out)
    (I : List Rho) (j : ℕ) (M : List (Msg × Rho)) : I <:+ (runReal S G a I j M).2.1 := by
  induction a generalizing I j M with
  | done o => exact List.suffix_refl I
  | hash x k ih => exact ih _ I j M
  | rand par k ih =>
    simp only [runReal]
    split_ifs
    · exact (List.suffix_cons _ I).trans (ih _ _ j M)
    · exact ih _ I j M
  | sign μ ρ' k ih =>
    simp only [runReal]
    split_ifs
    · exact ih _ I (j + 1) _
    · exact ih _ I j M

theorem runSim_suffix (S : Sys Q C Rho Sg Msg Coin) (H : Q → C) (a : Adv Q C Rho Sg Msg Out)
    (I : List Rho) (j : ℕ) (M : List (Msg × Rho)) : I <:+ (runSim S H a I j M).2.1 := by
  induction a generalizing I j M with
  | done o => exact List.suffix_refl I
  | hash x k ih => exact ih _ I j M
  | rand par k ih =>
    simp only [runSim]
    split_ifs
    · exact (List.suffix_cons _ I).trans (ih _ _ j M)
    · exact ih _ I j M
  | sign μ ρ' k ih =>
    simp only [runSim]
    split_ifs
    · exact ih _ I (j + 1) _
    · exact ih _ I j M

/-- A signature the reduction's run records is under the root or a handle the run issued. -/
theorem runSim_asked (S : Sys Q C Rho Sg Msg Coin) (H : Q → C) (a : Adv Q C Rho Sg Msg Out)
    (I : List Rho) (j : ℕ) (M : List (Msg × Rho)) :
    ∀ x ∈ (runSim S H a I j M).2.2, x ∈ M ∨ S.may (runSim S H a I j M).2.1 x.2 := by
  induction a generalizing I j M with
  | done o => exact fun x hx => Or.inl hx
  | hash x k ih => exact ih _ I j M
  | rand par k ih =>
    simp only [runSim]
    split_ifs
    · exact ih _ _ j M
    · exact ih _ I j M
  | sign μ ρ' k ih =>
    simp only [runSim]
    split_ifs with hm
    · intro x hx
      rcases ih _ I (j + 1) _ x hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (hm.imp id fun h => (runSim_suffix S H _ I (j + 1) _).subset h)
        · exact Or.inl h
      · exact Or.inr h
    · exact ih _ I j M

/-- Outside bad runs the reduction's run with H is the real game's run with H ∘ φ F, for F the
handles the real run ends with. -/
theorem ident (S : Sys Q C Rho Sg Msg Coin) (G H : Q → C) (F : List Rho)
    (hG : G = H ∘ S.φ F)
    (hsign : ∀ ρ, S.may F ρ → ∀ μ c, S.signR G ρ μ c = S.signS H ρ μ c)
    (a : Adv Q C Rho Sg Msg Out) (I : List Rho) (j : ℕ) (M : List (Msg × Rho))
    (hF : (runReal S G a I j M).2.1 = F) (hb : ¬ bad S F G a I j M) :
    runSim S H a I j M = runReal S G a I j M := by
  induction a generalizing I j M with
  | done o => rfl
  | hash x k ih =>
    simp only [bad, not_or, not_not] at hb
    simp only [runSim, runReal] at hF ⊢
    have e : H (S.φ I x) = G x := by rw [hG, Function.comp_apply, hb.1]
    rw [e]
    exact ih _ I j M hF hb.2
  | rand par k ih =>
    simp only [bad, not_or, not_and] at hb
    simp only [runSim, runReal] at hF ⊢
    by_cases ho : S.ok I par
    · simp only [ho, ↓reduceIte] at hF ⊢
      exact ih _ _ j M hF (hb.1 ho)
    · simp only [ho, ↓reduceIte] at hF ⊢
      exact ih _ I j M hF (hb.2 ho)
  | sign μ ρ k ih =>
    simp only [bad, not_or, not_and] at hb
    simp only [runSim, runReal] at hF ⊢
    by_cases hi : S.may I ρ
    · simp only [hi, ↓reduceIte] at hF ⊢
      have hρ : S.may F ρ := by
        rw [← hF]
        exact hi.imp id (runReal_sub S G _ I (j + 1) ((μ, ρ) :: M) ρ)
      rw [← hsign ρ hρ]
      exact ih _ I (j + 1) ((μ, ρ) :: M) hF (hb.1 hi)
    · simp only [hi, ↓reduceIte] at hF ⊢
      exact ih _ I j M hF (hb.2 hi)

section counting
variable {Ω : Type} [Fintype Ω] [Fintype Q] [Fintype C]

/-- The counting inequality of identical-until-bad, over the oracle and the rest of the
randomness ω. `win` is the real game's winning condition. The second set is the runs in which
the reduction's transcript wins under H ∘ φ F for its own final handles F, which is where the
forgery is converted. `bad`, injectivity and `good` are about the real run. -/
def UntilBad (S : Ω → Sys Q C Rho Sg Msg Coin) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × List Rho × List (Msg × Rho) → Prop) (good : (Q → C) × Ω → Prop) :
      Prop :=
  Fintype.card {p : (Q → C) × Ω // win p.1 p.2 (runReal (S p.2) p.1 a [] 0 [])}
    ≤ Fintype.card {p : (Q → C) × Ω //
        win (p.1 ∘ (S p.2).φ (runSim (S p.2) p.1 a [] 0 []).2.1) p.2
          (runSim (S p.2) p.1 a [] 0 [])}
      + Fintype.card {p : (Q → C) × Ω // bad (S p.2) (fin (S p.2) p.1 a) p.1 a [] 0 []}
      + Fintype.card {p : (Q → C) × Ω // ¬ Function.Injective ((S p.2).φ (fin (S p.2) p.1 a))}
      + Fintype.card {p : (Q → C) × Ω // ¬ good p}

/-- It holds when the two signers agree on the runs in `good`. -/
theorem until_bad (S : Ω → Sys Q C Rho Sg Msg Coin) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × List Rho × List (Msg × Rho) → Prop) (good : (Q → C) × Ω → Prop)
    (hsign : ∀ p : (Q → C) × Ω, good p → ∀ H : Q → C, ∀ ρ, (S p.2).may (fin (S p.2) p.1 a) ρ → ∀ μ
      c,
      (S p.2).signR (H ∘ (S p.2).φ (fin (S p.2) p.1 a)) ρ μ c = (S p.2).signS H ρ μ c) :
    UntilBad S a win good := by
  unfold UntilBad
  let A := (Finset.univ : Finset ((Q → C) × Ω)).filter
    fun p => win p.1 p.2 (runReal (S p.2) p.1 a [] 0 [])
  let B1 := (Finset.univ : Finset ((Q → C) × Ω)).filter
    fun p => win (p.1 ∘ (S p.2).φ (runSim (S p.2) p.1 a [] 0 []).2.1) p.2
      (runSim (S p.2) p.1 a [] 0 [])
  let B2 := (Finset.univ : Finset ((Q → C) × Ω)).filter
    fun p => bad (S p.2) (fin (S p.2) p.1 a) p.1 a [] 0 []
  let B3 := (Finset.univ : Finset ((Q → C) × Ω)).filter
    fun p => ¬ Function.Injective ((S p.2).φ (fin (S p.2) p.1 a))
  let B4 := (Finset.univ : Finset ((Q → C) × Ω)).filter fun p => ¬ good p
  -- the winning runs outside B2, B3 and B4
  let A1 := A.filter fun p => p ∉ B2 ∧ p ∉ B3 ∧ p ∉ B4
  -- send (G, ω) to (G ∘ φ⁻¹, ω) when φ F is injective
  let f : (Q → C) × Ω → (Q → C) × Ω := fun p =>
    if h : Function.Injective ((S p.2).φ (fin (S p.2) p.1 a)) then
      (p.1 ∘ (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)).symm, p.2)
    else p
  have hkey : ∀ p ∈ A1, (f p).2 = p.2 ∧ p.1 = (f p).1 ∘ (S p.2).φ (fin (S p.2) p.1 a)
      ∧ runSim (S p.2) (f p).1 a [] 0 [] = runReal (S p.2) p.1 a [] 0 [] := by
    intro p hp
    obtain ⟨G, ω⟩ := p
    simp only [A1, A, B2, B3, B4, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    obtain ⟨_, hb, hi, hg⟩ := hp
    have hfp : f (G, ω)
        = (G ∘ (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)).symm, ω) := by
      simp only [f, hi, ↓reduceDIte]
    have hcomp : G = (G ∘ (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)).symm)
        ∘ (S ω).φ (fin (S ω) G a) := by
      funext x
      simp only [Function.comp_apply]
      congr 1
      exact ((Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)).symm_apply_apply x).symm
    rw [hfp]
    refine ⟨rfl, hcomp, ?_⟩
    refine ident (S ω) G _ (fin (S ω) G a) hcomp ?_ a [] 0 [] rfl hb
    intro ρ hρ μ c
    have := hsign (G, ω) hg (G ∘ (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)).symm)
      ρ hρ μ c
    simp only at this
    rw [← hcomp] at this
    exact this
  have hmaps : ∀ p ∈ A1, f p ∈ B1 := by
    intro p hp
    obtain ⟨h2, hG, hrun⟩ := hkey p hp
    have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h2, hrun]
    have e : (runReal (S p.2) p.1 a [] 0 []).2.1 = fin (S p.2) p.1 a := rfl
    rw [e, ← hG]
    exact hw
  have hinj : Set.InjOn f A1 := by
    intro p hp p' hp' h
    obtain ⟨h2, hG, hrun⟩ := hkey p (Finset.mem_coe.mp hp)
    obtain ⟨h2', hG', hrun'⟩ := hkey p' (Finset.mem_coe.mp hp')
    have hω : p.2 = p'.2 := by rw [← h2, ← h2', h]
    have hr : runReal (S p.2) p.1 a [] 0 [] = runReal (S p'.2) p'.1 a [] 0 [] := by
      rw [← hrun, ← hrun', h, hω]
    have hF : fin (S p.2) p.1 a = fin (S p'.2) p'.1 a := by
      unfold fin; rw [hr]
    have h1 : p.1 = p'.1 := by
      rw [hG, hG', h, hF, hω]
    exact Prod.ext h1 hω
  have h1 : A1.card ≤ B1.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hsub : A ⊆ A1 ∪ (B2 ∪ B3 ∪ B4) := by
    intro p hp
    by_cases h : p ∈ B2 ∪ B3 ∪ B4
    · exact Finset.mem_union_right _ h
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ?_⟩)
      simp only [Finset.mem_union, not_or] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
  have hu : A.card ≤ B1.card + B2.card + B3.card + B4.card := by
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le A1 (B2 ∪ B3 ∪ B4)
    have h4 := Finset.card_union_le (B2 ∪ B3) B4
    have h5 := Finset.card_union_le B2 B3
    omega
  simp only [Fintype.card_subtype]
  exact hu

/-- The inequality without the runs where the redirection is not injective. -/
def UntilBad' (S : Ω → Sys Q C Rho Sg Msg Coin) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × List Rho × List (Msg × Rho) → Prop) (good : (Q → C) × Ω → Prop) :
      Prop :=
  Fintype.card {p : (Q → C) × Ω // win p.1 p.2 (runReal (S p.2) p.1 a [] 0 [])}
    ≤ Fintype.card {p : (Q → C) × Ω //
        win (p.1 ∘ (S p.2).φ (runSim (S p.2) p.1 a [] 0 []).2.1) p.2
          (runSim (S p.2) p.1 a [] 0 [])}
      + Fintype.card {p : (Q → C) × Ω // bad (S p.2) (fin (S p.2) p.1 a) p.1 a [] 0 []}
      + Fintype.card {p : (Q → C) × Ω // ¬ good p}

theorem UntilBad.of_injective {S : Ω → Sys Q C Rho Sg Msg Coin}
    {a : Adv Q C Rho Sg Msg Out} {win : (Q → C) → Ω → Out × List Rho × List (Msg × Rho) → Prop}
    {good : (Q → C) × Ω → Prop} (h : UntilBad S a win good)
    (hi : ∀ ω I, Function.Injective ((S ω).φ I)) : UntilBad' S a win good := by
  unfold UntilBad at h
  unfold UntilBad'
  have h0 : Fintype.card {p : (Q → C) × Ω //
      ¬ Function.Injective ((S p.2).φ (fin (S p.2) p.1 a))} = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun p => p.2 (hi p.1.2 _)⟩
  omega

/-- Runs the adversary wins in the real game, over the oracle and ω. -/
noncomputable def realWins (S : Ω → Sys Q C Rho Sg Msg Coin) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × List Rho × List (Msg × Rho) → Prop) : ℕ :=
  Fintype.card {p : (Q → C) × Ω // win p.1 p.2 (runReal (S p.2) p.1 a [] 0 [])}

/-- Runs in which the reduction's transcript wins under the redirected oracle. -/
noncomputable def simWins (S : Ω → Sys Q C Rho Sg Msg Coin) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × List Rho × List (Msg × Rho) → Prop) : ℕ :=
  Fintype.card {p : (Q → C) × Ω //
    win (p.1 ∘ (S p.2).φ (runSim (S p.2) p.1 a [] 0 []).2.1) p.2 (runSim (S p.2) p.1 a [] 0 [])}

/-- All runs. -/
noncomputable def allRuns (Q C Ω : Type) [Fintype Q] [Fintype C] [Fintype Ω] : ℕ :=
  Fintype.card ((Q → C) × Ω)

/-- Runs with a property. -/
noncomputable def countRuns (P : (Q → C) × Ω → Prop) : ℕ := Fintype.card {p : (Q → C) × Ω // P p}

theorem simWins_le (S : Ω → Sys Q C Rho Sg Msg Coin) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × List Rho × List (Msg × Rho) → Prop) (P : (Q → C) × Ω → Prop)
    (h : ∀ p : (Q → C) × Ω, win (p.1 ∘ (S p.2).φ (runSim (S p.2) p.1 a [] 0 []).2.1) p.2
      (runSim (S p.2) p.1 a [] 0 []) → P p) :
    simWins S a win ≤ countRuns P :=
  Fintype.card_subtype_mono _ _ h

/-- A property that holds for at most B/c of the values of f, for each oracle and ω', holds
for at most B/c of the runs. -/
theorem fiber_count {Ω' T : Type} [Fintype Ω'] [Fintype T] (P : (Q → C) × (Ω' × T) → Prop)
    (B c : ℕ)
    (hb : ∀ (G : Q → C) (ω' : Ω'), (Finset.univ.filter fun f : T => P (G, (ω', f))).card * c ≤ B) :
    Fintype.card {p : (Q → C) × (Ω' × T) // P p} * c ≤ Fintype.card ((Q → C) × Ω') * B := by
  let Bd := (Finset.univ : Finset ((Q → C) × (Ω' × T))).filter P
  have hfib : ∀ x : (Q → C) × Ω', (Bd.filter fun p => (p.1, p.2.1) = x).card * c ≤ B := by
    intro x
    refine le_trans (Nat.mul_le_mul_right _ ?_) (hb x.1 x.2)
    refine Finset.card_le_card_of_injOn (fun p => p.2.2) ?_ ?_
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := (Finset.mem_filter.mp h1.1).2
      have e : p = (x.1, (x.2, p.2.2)) := by
        rw [← h1.2]
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [e] at h2
      exact h2
    · intro p hp p' hp' hpp
      have h1 := (Finset.mem_filter.mp hp).2
      have h1' := (Finset.mem_filter.mp hp').2
      have e1 := congrArg Prod.fst (h1.trans h1'.symm)
      have e2 := congrArg Prod.snd (h1.trans h1'.symm)
      simp only at e1 e2 hpp
      exact Prod.ext e1 (Prod.ext e2 hpp)
  rw [Fintype.card_subtype]
  change Bd.card * c ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (Q → C) × (Ω' × T) => (p.1, p.2.1))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun x _ => hfib x) ?_
  simp

/-- When ω is a pair (ω', f), and for each oracle and ω' the f whose run is bad number at most
B1/c of the |T| values of f and those whose run is not good at most B2/c, the real game is won
at most (B1 + B2)/(c·|T|) more often than the reduction wins. -/
theorem UntilBad'.fiber {Ω' T : Type} [Fintype Ω'] [Fintype T]
    {S : Ω' × T → Sys Q C Rho Sg Msg Coin} {a : Adv Q C Rho Sg Msg Out}
    {win : (Q → C) → Ω' × T → Out × List Rho × List (Msg × Rho) → Prop} {good : (Q → C) × (Ω' × T)
      → Prop}
    (h : UntilBad' S a win good) (B1 B2 c : ℕ)
    (hb : ∀ (G : Q → C) (ω' : Ω'),
      (Finset.univ.filter fun f : T =>
        bad (S (ω', f)) (fin (S (ω', f)) G a) G a [] 0 []).card * c ≤ B1)
    (hg : ∀ (G : Q → C) (ω' : Ω'),
      (Finset.univ.filter fun f : T => ¬ good (G, (ω', f))).card * c ≤ B2) :
    realWins S a win * (c * Fintype.card T)
      ≤ simWins S a win * (c * Fintype.card T) + (B1 + B2) * allRuns Q C (Ω' × T) := by
  unfold UntilBad' at h
  unfold realWins simWins allRuns
  have h1 := fiber_count (fun p : (Q → C) × (Ω' × T) =>
    bad (S p.2) (fin (S p.2) p.1 a) p.1 a [] 0 []) B1 c hb
  have h2 : Fintype.card {p : (Q → C) × (Ω' × T) // ¬ good p} * c
      ≤ Fintype.card ((Q → C) × Ω') * B2 := by
    convert fiber_count (fun p : (Q → C) × (Ω' × T) => ¬ good p) B2 c
      (fun G ω' => by convert hg G ω') using 2
    congr!
  have hall : Fintype.card ((Q → C) × (Ω' × T)) = Fintype.card ((Q → C) × Ω') * Fintype.card T := by
    simp only [Fintype.card_prod]; ring
  rw [hall]
  generalize Fintype.card {p : (Q → C) × (Ω' × T) //
    win (p.1 ∘ (S p.2).φ (runSim (S p.2) p.1 a [] 0 []).2.1) p.2
      (runSim (S p.2) p.1 a [] 0 [])} = X at h ⊢
  generalize Fintype.card {p : (Q → C) × (Ω' × T) //
    win p.1 p.2 (runReal (S p.2) p.1 a [] 0 [])} = Y at h ⊢
  generalize Fintype.card {p : (Q → C) × (Ω' × T) //
    bad (S p.2) (fin (S p.2) p.1 a) p.1 a [] 0 []} = Z1 at h h1
  generalize Fintype.card {p : (Q → C) × (Ω' × T) // ¬ good p} = Z2 at h h2
  generalize Fintype.card ((Q → C) × Ω') = K at h1 h2 ⊢
  calc Y * (c * Fintype.card T) ≤ (X + Z1 + Z2) * (c * Fintype.card T) :=
        Nat.mul_le_mul_right _ h
    _ = X * (c * Fintype.card T) + (Z1 * c + Z2 * c) * Fintype.card T := by ring
    _ ≤ X * (c * Fintype.card T) + (K * B1 + K * B2) * Fintype.card T :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add h1 h2)) _
    _ = X * (c * Fintype.card T) + (B1 + B2) * (K * Fintype.card T) := by ring

end counting

#print axioms ident
#print axioms until_bad
#print axioms UntilBad'.fiber
#print axioms fiber_count
