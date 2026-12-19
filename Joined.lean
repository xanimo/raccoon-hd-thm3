/-
`Game.Sys` built from the scheme of `Thm3`, so that `until_bad` speaks about Raccoon-G's signer.

Queries are (key, message, commitment). A query at the base key goes to the base key with the
identity tweak ρ0 in the message, and after n tweaks a query at a key one of them gives goes to
the base key with that tweak in the message. `scheme_until_bad` is the counting inequality for
this system:  real wins ≤ reduction wins + bad runs + runs in which two of the first N tweaks,
or one of them and ρ0, give one key.
-/
import Thm3
import Game

open Classical

variable {R L M W Msg Rho Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- ρ0 for the base key, else the first of the first n tweaks whose key is v. -/
noncomputable def lookupN (pk : Rho → M) (t : M) (ρ0 : Rho) (ρs : ℕ → Rho) (n : ℕ) (v : M) :
    Option Rho :=
  if v = t then some ρ0
  else if h : ∃ i, i < n ∧ pk (ρs i) = v then some (ρs (Nat.find h)) else none

/-- No two of the first N tweaks give one key, and none but ρ0 gives the base key. -/
def distinctKeys (pk : Rho → M) (t : M) (ρ0 : Rho) (ρs : ℕ → Rho) (N : ℕ) : Prop :=
  (∀ i < N, ∀ j < N, pk (ρs i) = pk (ρs j) → ρs i = ρs j) ∧ ∀ i < N, pk (ρs i) = t → ρs i = ρ0

theorem lookupN_issued (pk : Rho → M) (t : M) (ρ0 : Rho) (ρs : ℕ → Rho) (N : ℕ)
    (hd : distinctKeys pk t ρ0 ρs N) (i : ℕ) (hi : i < N) :
    lookupN pk t ρ0 ρs N (pk (ρs i)) = some (ρs i) := by
  unfold lookupN
  by_cases hv : pk (ρs i) = t
  · rw [if_pos hv, hd.2 i hi hv]
  · have h : ∃ j, j < N ∧ pk (ρs j) = pk (ρs i) := ⟨i, hi, rfl⟩
    rw [if_neg hv, dif_pos h]
    obtain ⟨hlt, heq⟩ := Nat.find_spec h
    exact congrArg some (hd.1 _ hlt _ hi heq)

theorem lookupN_pk (pk : Rho → M) (t : M) (ρ0 : Rho) (ρs : ℕ → Rho) (n : ℕ) (hpk0 : pk ρ0 = t)
    (v : M) (ρ : Rho) (h : lookupN pk t ρ0 ρs n v = some ρ) : pk ρ = v := by
  unfold lookupN at h
  by_cases hv : v = t
  · rw [if_pos hv] at h
    rw [← Option.some.inj h, hpk0, hv]
  · rw [if_neg hv] at h
    by_cases he : ∃ i, i < n ∧ pk (ρs i) = v
    · rw [dif_pos he] at h
      rw [← Option.some.inj h]
      exact (Nat.find_spec he).2
    · rw [dif_neg he] at h
      exact absurd h (by simp)

/-- The lookup changes between n and N only at a key that a tweak from n on gives. -/
theorem lookupN_change (pk : Rho → M) (t : M) (ρ0 : Rho) (ρs : ℕ → Rho) (n N : ℕ) (hn : n ≤ N)
    (v : M) (h : lookupN pk t ρ0 ρs n v ≠ lookupN pk t ρ0 ρs N v) :
    ∃ i, n ≤ i ∧ i < N ∧ pk (ρs i) = v := by
  by_contra hc
  push_neg at hc
  apply h
  unfold lookupN
  by_cases hv : v = t
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv]
    by_cases he : ∃ i, i < n ∧ pk (ρs i) = v
    · have heN : ∃ i, i < N ∧ pk (ρs i) = v :=
        ⟨_, lt_of_lt_of_le (Nat.find_spec he).1 hn, (Nat.find_spec he).2⟩
      rw [dif_pos he, dif_pos heN]
      have h1 : Nat.find heN ≤ Nat.find he :=
        Nat.find_min' heN ⟨lt_of_lt_of_le (Nat.find_spec he).1 hn, (Nat.find_spec he).2⟩
      have h2 : Nat.find he ≤ Nat.find heN := by
        refine Nat.find_min' he ⟨?_, (Nat.find_spec heN).2⟩
        by_contra hlt
        exact hc _ (not_lt.mp hlt) (Nat.find_spec heN).1 (Nat.find_spec heN).2
      rw [le_antisymm h1 h2]
    · have heN : ¬ ∃ i, i < N ∧ pk (ρs i) = v := by
        rintro ⟨i, hi, hp⟩
        by_cases hin : i < n
        · exact he ⟨i, hin, hp⟩
        · exact hc i (not_lt.mp hin) hi hp
      rw [dif_neg he, dif_neg heN]

/-- The redirection is injective at every n. -/
theorem scheme_redirect_injective (enc : Msg → Rho → Msg) (pk : Rho → M) (t : M) (ρ0 : Rho)
    (ρs : ℕ → Rho) (n : ℕ) (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (hpk0 : pk ρ0 = t) :
    Function.Injective (redirect (W := W) (lookupN pk t ρ0 ρs n) enc t) :=
  redirect_injective _ enc t pk henc (lookupN_pk pk t ρ0 ρs n hpk0) (by simp [lookupN])

/-- The game's system for the scheme: `pk ρ` and `s + s' ρ` are the key pair a tweak gives,
the real signer signs with them, and the reduction converts a base signature on ⟨μ, ρ⟩.
The oracle's range is a type Ch of challenges that `ch` puts in the ring. -/
noncomputable def schemeSys (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) : Sys (M × Msg × W) Ch Rho (R × L × W) Msg (L × M) where
  ρs := ρs
  cs := cs
  issued n ρ := ∃ i, i < n ∧ ρs i = ρ
  φ n := redirect (lookupN pk t ρ0 ρs n) enc t
  signR G ρ μ c := sign (ch ∘ G) A p rt rnd (pk ρ) (s + s' ρ) μ c.1 c.2
  signS H ρ μ c := conv A p rt rnd t (pk ρ) (s' ρ) (sign (ch ∘ H) A p rt rnd t s (enc μ ρ) c.1 c.2)

/-- The two signers agree when the keys are distinct. -/
theorem scheme_hsign (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) (N : ℕ) (hd : distinctKeys pk t ρ0 ρs N)
    (H : M × Msg × W → Ch) :
    ∀ n ≤ N, ∀ ρ, (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).issued n ρ → ∀ μ c,
      (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).signR
          (H ∘ (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).φ N) ρ μ c
        = (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).signS H ρ μ c := by
  rintro n hn ρ ⟨i, hi, rfl⟩ μ c
  exact sign_sim_redirect _ enc (ch ∘ H) A p rt rnd t (pk (ρs i)) s (s' (ρs i)) μ (ρs i) c.1 c.2
    (lookupN_issued pk t ρ0 ρs N hd i (lt_of_lt_of_le hi hn))

/-- A hash query is redirected differently when made than at the end only if it is at a key
that a tweak not yet issued gives: this is the event `bad` counts. -/
theorem scheme_bad_query (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) (n N : ℕ) (hn : n ≤ N) (x : M × Msg × W)
    (h : (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).φ n x
      ≠ (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).φ N x) :
    ∃ i, n ≤ i ∧ i < N ∧ pk (ρs i) = x.1 := by
  refine lookupN_change pk t ρ0 ρs n N hn x.1 fun he => h ?_
  simp only [schemeSys, redirect, he]

section counting
variable {Ω Out : Type} [Fintype Ω] [Fintype M] [Fintype Msg] [Fintype W] [Fintype Ch]

/-- The counting inequality for the scheme. ω carries the key pair, the tweaks and the
signer's coins. The message encoding is injective and ρ0 gives the base key. -/
theorem scheme_until_bad (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (ρ0 : Rho) (t : Ω → M) (s : Ω → L) (pk : Ω → Rho → M)
    (s' : Ω → Rho → L) (ρs : Ω → ℕ → Rho) (cs : Ω → ℕ → L × M) (N : ℕ)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out)
    (win : (M × Msg × W → Ch) → Ω → Out × ℕ × List Msg → Prop)
    (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (hpk0 : ∀ ω, pk ω ρ0 = t ω) :
    UntilBad'
      (fun ω => schemeSys ch A p rt rnd enc (t ω) (s ω) ρ0 (pk ω) (s' ω) (ρs ω) (cs ω)) N a win
      (fun ω => distinctKeys (pk ω) (t ω) ρ0 (ρs ω) N) :=
  (until_bad _ N a win _ fun ω hg H =>
    scheme_hsign ch A p rt rnd enc (t ω) (s ω) ρ0 (pk ω) (s' ω) (ρs ω) (cs ω) N hg H).of_injective
    fun ω => scheme_redirect_injective enc (pk ω) (t ω) ρ0 (ρs ω) N henc (hpk0 ω)

end counting

#print axioms scheme_until_bad
#print axioms scheme_bad_query
