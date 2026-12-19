/-
The identical-until-bad step of the reduction, with the adversary as an interaction tree.

The reduction answers a hash query x made after n tweaks were issued with H (φ n x), where
φ n redirects the keys rerandomized by those n tweaks. The real game answers with one fixed
oracle. `ident` says the two runs are the same run when the oracle is H ∘ φ N, unless a query
is redirected differently at the time it is made than at the end. `until_bad` turns that into
the counting inequality  real wins ≤ reduction wins + bad runs + runs where φ N is not injective
+ runs outside `good`, where `good` is where the two signers are known to agree.
-/
import Mathlib

open Classical

/-- An adversary: it stops, asks the hash, asks for a tweak, or asks for a signature. -/
inductive Adv (Q C Rho Sg Msg Out : Type) : Type
  | done : Out → Adv Q C Rho Sg Msg Out
  | hash : Q → (C → Adv Q C Rho Sg Msg Out) → Adv Q C Rho Sg Msg Out
  | rand : (Rho → Adv Q C Rho Sg Msg Out) → Adv Q C Rho Sg Msg Out
  | sign : Msg → Rho → (Option Sg → Adv Q C Rho Sg Msg Out) → Adv Q C Rho Sg Msg Out

/-- The randomness of one run apart from the oracle, and the two ways a signature is made. -/
structure Sys (Q C Rho Sg Msg Coin : Type) where
  /-- the tweaks O_rand returns, in order -/
  ρs : ℕ → Rho
  /-- the signer's coins, in order -/
  cs : ℕ → Coin
  /-- whether a tweak has been issued after n calls -/
  issued : ℕ → Rho → Prop
  /-- where a hash query goes after n tweaks -/
  φ : ℕ → Q → Q
  /-- Sign(sk_ρ, μ) with an oracle and coins -/
  signR : (Q → C) → Rho → Msg → Coin → Sg
  /-- the reduction's answer, from the base signer with oracle H -/
  signS : (Q → C) → Rho → Msg → Coin → Sg

variable {Q C Rho Sg Msg Out Coin : Type}

/-- The UF-CMA-HRK game with oracle G. State: tweaks issued, signatures made, messages asked. -/
noncomputable def runReal (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) :
    Adv Q C Rho Sg Msg Out → ℕ → ℕ → List Msg → Out × ℕ × List Msg
  | .done o, n, _, M => (o, n, M)
  | .hash x k, n, j, M => runReal S G (k (G x)) n j M
  | .rand k, n, j, M => runReal S G (k (S.ρs n)) (n + 1) j M
  | .sign μ ρ k, n, j, M =>
    if S.issued n ρ then runReal S G (k (some (S.signR G ρ μ (S.cs j)))) n (j + 1) (μ :: M)
    else runReal S G (k none) n j M

/-- The reduction's run inside the base game with oracle H. -/
noncomputable def runSim (S : Sys Q C Rho Sg Msg Coin) (H : Q → C) :
    Adv Q C Rho Sg Msg Out → ℕ → ℕ → List Msg → Out × ℕ × List Msg
  | .done o, n, _, M => (o, n, M)
  | .hash x k, n, j, M => runSim S H (k (H (S.φ n x))) n j M
  | .rand k, n, j, M => runSim S H (k (S.ρs n)) (n + 1) j M
  | .sign μ ρ k, n, j, M =>
    if S.issued n ρ then runSim S H (k (some (S.signS H ρ μ (S.cs j)))) n (j + 1) (μ :: M)
    else runSim S H (k none) n j M

/-- A run is bad if a hash query is redirected differently when made than after N tweaks,
or more than N tweaks are asked for. -/
def bad (S : Sys Q C Rho Sg Msg Coin) (N : ℕ) (H : Q → C) :
    Adv Q C Rho Sg Msg Out → ℕ → ℕ → List Msg → Prop
  | .done _, _, _, _ => False
  | .hash x k, n, j, M => S.φ n x ≠ S.φ N x ∨ bad S N H (k (H (S.φ n x))) n j M
  | .rand k, n, j, M => N ≤ n ∨ bad S N H (k (S.ρs n)) (n + 1) j M
  | .sign μ ρ k, n, j, M =>
    (S.issued n ρ ∧ bad S N H (k (some (S.signS H ρ μ (S.cs j)))) n (j + 1) (μ :: M))
    ∨ (¬ S.issued n ρ ∧ bad S N H (k none) n j M)

/-- Outside bad runs the reduction's run is the real game's run with oracle H ∘ φ N. -/
theorem ident (S : Sys Q C Rho Sg Msg Coin) (N : ℕ) (H : Q → C)
    (hsign : ∀ n ≤ N, ∀ ρ, S.issued n ρ → ∀ μ c, S.signR (H ∘ S.φ N) ρ μ c = S.signS H ρ μ c)
    (a : Adv Q C Rho Sg Msg Out) (n j : ℕ) (M : List Msg) (hn : n ≤ N)
    (hb : ¬ bad S N H a n j M) :
    runSim S H a n j M = runReal S (H ∘ S.φ N) a n j M := by
  induction a generalizing n j M with
  | done o => rfl
  | hash x k ih =>
    simp only [bad, not_or, not_not] at hb
    simp only [runSim, runReal, Function.comp_apply]
    rw [← hb.1]
    exact ih _ n j M hn hb.2
  | rand k ih =>
    simp only [bad, not_or, not_le] at hb
    simp only [runSim, runReal]
    exact ih _ (n + 1) j M hb.1 hb.2
  | sign μ ρ k ih =>
    simp only [bad, not_or, not_and] at hb
    simp only [runSim, runReal]
    by_cases hi : S.issued n ρ
    · rw [if_pos hi, if_pos hi, hsign n hn ρ hi]
      exact ih _ n (j + 1) (μ :: M) hn (hb.1 hi)
    · rw [if_neg hi, if_neg hi]
      exact ih _ n j M hn (hb.2 hi)

section counting
variable {Ω : Type} [Fintype Ω] [Fintype Q] [Fintype C]

/-- The counting inequality of identical-until-bad, over the oracle and the rest of the
randomness ω. `win` is the real game's winning condition. The second set is the runs in which
the reduction's transcript wins under H ∘ φ N, which is where the forgery is converted. -/
def UntilBad (S : Ω → Sys Q C Rho Sg Msg Coin) (N : ℕ) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × ℕ × List Msg → Prop) (good : Ω → Prop) : Prop :=
  Fintype.card {p : (Q → C) × Ω // win p.1 p.2 (runReal (S p.2) p.1 a 0 0 [])}
    ≤ Fintype.card {p : (Q → C) × Ω //
        win (p.1 ∘ (S p.2).φ N) p.2 (runSim (S p.2) p.1 a 0 0 [])}
      + Fintype.card {p : (Q → C) × Ω // bad (S p.2) N p.1 a 0 0 []}
      + Fintype.card {p : (Q → C) × Ω // ¬ Function.Injective ((S p.2).φ N)}
      + Fintype.card {p : (Q → C) × Ω // ¬ good p.2}

/-- It holds when the two signers agree on the runs in `good`. -/
theorem until_bad (S : Ω → Sys Q C Rho Sg Msg Coin) (N : ℕ) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × ℕ × List Msg → Prop) (good : Ω → Prop)
    (hsign : ∀ ω, good ω → ∀ H, ∀ n ≤ N, ∀ ρ, (S ω).issued n ρ → ∀ μ c,
      (S ω).signR (H ∘ (S ω).φ N) ρ μ c = (S ω).signS H ρ μ c) :
    UntilBad S N a win good := by
  unfold UntilBad
  -- send (G, ω) to (G ∘ φ⁻¹, ω) when φ N is injective, so that the image composed with φ is G
  let f : (Q → C) × Ω → (Q → C) × Ω := fun p =>
    if h : Function.Injective ((S p.2).φ N) then
      (p.1 ∘ (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)).symm, p.2)
    else p
  have hf2 : ∀ p, (f p).2 = p.2 := by
    intro p; simp only [f]; split_ifs <;> rfl
  have hfinj : Function.Injective f := by
    intro p p' h
    have h2 : p.2 = p'.2 := by rw [← hf2 p, ← hf2 p', h]
    obtain ⟨G, ω⟩ := p
    obtain ⟨G', ω'⟩ := p'
    simp only at h2
    subst h2
    simp only [f] at h
    by_cases hi : Function.Injective ((S ω).φ N)
    · rw [dif_pos hi, dif_pos hi] at h
      have h1 := congrArg Prod.fst h
      simp only at h1
      have : G = G' := by
        funext x
        have := congrFun h1 ((Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)) x)
        simpa using this
      rw [this]
    · rw [dif_neg hi, dif_neg hi] at h
      exact h
  have hcomp : ∀ (G : Q → C) ω (h : Function.Injective ((S ω).φ N)),
      (G ∘ (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)).symm) ∘ (S ω).φ N = G := by
    intro G ω h
    funext x
    simp only [Function.comp_apply]
    congr 1
    exact (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)).symm_apply_apply x
  let A := (Finset.univ : Finset ((Q → C) × Ω)).filter
    fun p => win p.1 p.2 (runReal (S p.2) p.1 a 0 0 [])
  let B1 := (Finset.univ : Finset ((Q → C) × Ω)).filter
    fun p => win (p.1 ∘ (S p.2).φ N) p.2 (runSim (S p.2) p.1 a 0 0 [])
  let B2 := (Finset.univ : Finset ((Q → C) × Ω)).filter fun p => bad (S p.2) N p.1 a 0 0 []
  let B3 := (Finset.univ : Finset ((Q → C) × Ω)).filter
    fun p => ¬ Function.Injective ((S p.2).φ N)
  let B4 := (Finset.univ : Finset ((Q → C) × Ω)).filter fun p => ¬ good p.2
  have hmaps : ∀ p ∈ A, f p ∈ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro p hp
    obtain ⟨G, ω⟩ := p
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [B1, B2, B3, B4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hg : good ω
    swap
    · exact Or.inr (by rw [hf2]; exact hg)
    by_cases hi : Function.Injective ((S ω).φ N)
    · have hfp : f (G, ω)
          = (G ∘ (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)).symm, ω) := by
        simp only [f]; rw [dif_pos hi]
      rw [hfp]
      by_cases hb : bad (S ω) N (G ∘ (Equiv.ofBijective _
          (Finite.injective_iff_bijective.mp hi)).symm) a 0 0 []
      · exact Or.inl (Or.inl (Or.inr hb))
      · refine Or.inl (Or.inl (Or.inl ?_))
        have := ident (S ω) N _ (hsign ω hg _) a 0 0 [] (Nat.zero_le N) hb
        simp only
        rw [this, hcomp G ω hi]
        exact hp
    · have hfp : f (G, ω) = (G, ω) := by simp only [f]; rw [dif_neg hi]
      rw [hfp]
      exact Or.inl (Or.inr hi)
  have hcard : A.card ≤ (B1 ∪ B2 ∪ B3 ∪ B4).card :=
    Finset.card_le_card_of_injOn f hmaps (hfinj.injOn)
  have hu : (B1 ∪ B2 ∪ B3 ∪ B4).card ≤ B1.card + B2.card + B3.card + B4.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  simp only [Fintype.card_subtype]
  exact hcard.trans hu

/-- The inequality without the runs where the redirection is not injective. -/
def UntilBad' (S : Ω → Sys Q C Rho Sg Msg Coin) (N : ℕ) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × ℕ × List Msg → Prop) (good : Ω → Prop) : Prop :=
  Fintype.card {p : (Q → C) × Ω // win p.1 p.2 (runReal (S p.2) p.1 a 0 0 [])}
    ≤ Fintype.card {p : (Q → C) × Ω //
        win (p.1 ∘ (S p.2).φ N) p.2 (runSim (S p.2) p.1 a 0 0 [])}
      + Fintype.card {p : (Q → C) × Ω // bad (S p.2) N p.1 a 0 0 []}
      + Fintype.card {p : (Q → C) × Ω // ¬ good p.2}

theorem UntilBad.of_injective {S : Ω → Sys Q C Rho Sg Msg Coin} {N : ℕ}
    {a : Adv Q C Rho Sg Msg Out} {win : (Q → C) → Ω → Out × ℕ × List Msg → Prop}
    {good : Ω → Prop} (h : UntilBad S N a win good)
    (hi : ∀ ω, Function.Injective ((S ω).φ N)) : UntilBad' S N a win good := by
  unfold UntilBad at h
  unfold UntilBad'
  have h0 : Fintype.card {p : (Q → C) × Ω // ¬ Function.Injective ((S p.2).φ N)} = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun p => p.2 (hi p.1.2)⟩
  omega

/-- Runs the adversary wins in the real game, over the oracle and ω. -/
noncomputable def realWins (S : Ω → Sys Q C Rho Sg Msg Coin) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × ℕ × List Msg → Prop) : ℕ :=
  Fintype.card {p : (Q → C) × Ω // win p.1 p.2 (runReal (S p.2) p.1 a 0 0 [])}

/-- Runs in which the reduction's transcript wins under the redirected oracle. -/
noncomputable def simWins (S : Ω → Sys Q C Rho Sg Msg Coin) (N : ℕ) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × ℕ × List Msg → Prop) : ℕ :=
  Fintype.card {p : (Q → C) × Ω // win (p.1 ∘ (S p.2).φ N) p.2 (runSim (S p.2) p.1 a 0 0 [])}

/-- All runs. -/
noncomputable def allRuns (Q C Ω : Type) [Fintype Q] [Fintype C] [Fintype Ω] : ℕ :=
  Fintype.card ((Q → C) × Ω)

/-- Runs with a property. -/
noncomputable def countRuns (P : (Q → C) × Ω → Prop) : ℕ := Fintype.card {p : (Q → C) × Ω // P p}

theorem simWins_le (S : Ω → Sys Q C Rho Sg Msg Coin) (N : ℕ) (a : Adv Q C Rho Sg Msg Out)
    (win : (Q → C) → Ω → Out × ℕ × List Msg → Prop) (P : (Q → C) × Ω → Prop)
    (h : ∀ p : (Q → C) × Ω, win (p.1 ∘ (S p.2).φ N) p.2 (runSim (S p.2) p.1 a 0 0 []) → P p) :
    simWins S N a win ≤ countRuns P :=
  Fintype.card_subtype_mono _ _ h

/-- When ω is a pair (ω', f), every run is good, and for each oracle and ω' the bad f number
at most B/c of the |T| values of f, the real game is won at most B/(c·|T|) more often than
the reduction wins. -/
theorem UntilBad'.fiber {Ω' T : Type} [Fintype Ω'] [Fintype T]
    {S : Ω' × T → Sys Q C Rho Sg Msg Coin} {N : ℕ} {a : Adv Q C Rho Sg Msg Out}
    {win : (Q → C) → Ω' × T → Out × ℕ × List Msg → Prop} {good : Ω' × T → Prop}
    (h : UntilBad' S N a win good) (hg : ∀ ω, good ω) (B c : ℕ)
    (hb : ∀ (H : Q → C) (ω' : Ω'),
      (Finset.univ.filter fun f : T => bad (S (ω', f)) N H a 0 0 []).card * c ≤ B) :
    realWins S a win * (c * Fintype.card T)
      ≤ simWins S N a win * (c * Fintype.card T) + B * allRuns Q C (Ω' × T) := by
  unfold UntilBad' at h
  unfold realWins simWins allRuns
  have h0 : Fintype.card {p : (Q → C) × (Ω' × T) // ¬ good p.2} = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun p => p.2 (hg p.1.2)⟩
  let Bd := (Finset.univ : Finset ((Q → C) × (Ω' × T))).filter fun p => bad (S p.2) N p.1 a 0 0 []
  have hBd : Fintype.card {p : (Q → C) × (Ω' × T) // bad (S p.2) N p.1 a 0 0 []} = Bd.card := by
    rw [Fintype.card_subtype]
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
  have hsum : Bd.card * c ≤ Fintype.card ((Q → C) × Ω') * B := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (Q → C) × (Ω' × T) => (p.1, p.2.1))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun x _ => hfib x) ?_
    simp
  have hall : Fintype.card ((Q → C) × (Ω' × T)) = Fintype.card ((Q → C) × Ω') * Fintype.card T := by
    simp only [Fintype.card_prod]; ring
  rw [hBd, h0] at h
  rw [hall]
  generalize Fintype.card {p : (Q → C) × (Ω' × T) //
    win (p.1 ∘ (S p.2).φ N) p.2 (runSim (S p.2) p.1 a 0 0 [])} = X at h ⊢
  generalize Fintype.card {p : (Q → C) × (Ω' × T) //
    win p.1 p.2 (runReal (S p.2) p.1 a 0 0 [])} = Y at h ⊢
  calc Y * (c * Fintype.card T) ≤ (X + Bd.card + 0) * (c * Fintype.card T) :=
        Nat.mul_le_mul_right _ h
    _ = X * (c * Fintype.card T) + Bd.card * c * Fintype.card T := by ring
    _ ≤ X * (c * Fintype.card T) + Fintype.card ((Q → C) × Ω') * B * Fintype.card T :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hsum) _
    _ = X * (c * Fintype.card T) + B * (Fintype.card ((Q → C) × Ω') * Fintype.card T) := by ring

end counting

#print axioms ident
#print axioms until_bad
#print axioms UntilBad'.fiber
