/-
`Game.Sys` built from the scheme of `Thm3`, so that `until_bad` speaks about Raccoon-G's signer.

Queries are (key, base message, commitment). A query at the base key goes to the base key with the
identity handle ρ0 in the message, and with handles I issued a query at a key one of them gives
goes to the base key with that handle in the message. `scheme_until_bad` is the counting
inequality for this system:  real wins ≤ reduction wins + bad runs + runs that end with two
handles, or one and ρ0, on one key.
-/
import Redir
import Game

open Classical

variable {R L M W Msg MsgB Rho Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- ρ0 for the base key, else the oldest handle in I whose key is v. -/
noncomputable def lookupL (pk : Rho → M) (t : M) (ρ0 : Rho) (I : List Rho) (v : M) : Option Rho :=
  if v = t then some ρ0 else I.reverse.find? fun ρ => decide (pk ρ = v)

/-- No two handles in F give one key, and none but ρ0 gives the base key. -/
def distinctKeys (pk : Rho → M) (t : M) (ρ0 : Rho) (F : List Rho) : Prop :=
  (∀ ρ ∈ F, ∀ ρ' ∈ F, pk ρ = pk ρ' → ρ = ρ') ∧ ∀ ρ ∈ F, pk ρ = t → ρ = ρ0

theorem lookupL_issued (pk : Rho → M) (t : M) (ρ0 : Rho) (F : List Rho)
    (hd : distinctKeys pk t ρ0 F) (ρ : Rho) (hρ : ρ ∈ F) :
    lookupL pk t ρ0 F (pk ρ) = some ρ := by
  unfold lookupL
  by_cases hv : pk ρ = t
  · rw [if_pos hv, hd.2 ρ hρ hv]
  · rw [if_neg hv]
    cases h : F.reverse.find? fun ρ' => decide (pk ρ' = pk ρ) with
    | none =>
      have := List.find?_eq_none.mp h ρ (List.mem_reverse.mpr hρ)
      simp at this
    | some ρ' =>
      have h1 := List.find?_some h
      have h2 := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
      exact congrArg some (hd.1 ρ' h2 ρ hρ (by simpa using h1))

theorem lookupL_may (pk : Rho → M) (t : M) (ρ0 : Rho) (F : List Rho)
    (hd : distinctKeys pk t ρ0 F) (hpk0 : pk ρ0 = t) (ρ : Rho) (hρ : ρ = ρ0 ∨ ρ ∈ F) :
    lookupL pk t ρ0 F (pk ρ) = some ρ := by
  rcases hρ with rfl | h
  · simp [lookupL, hpk0]
  · exact lookupL_issued pk t ρ0 F hd ρ h

/-- With distinct keys, two handles in play with one key are one handle. -/
theorem keys_eq (pk : Rho → M) (t : M) (ρ0 : Rho) (F : List Rho)
    (hd : distinctKeys pk t ρ0 F) (hpk0 : pk ρ0 = t) (ρ ρ' : Rho) (h : ρ = ρ0 ∨ ρ ∈ F)
    (h' : ρ' = ρ0 ∨ ρ' ∈ F) (e : pk ρ = pk ρ') : ρ = ρ' :=
  Option.some.inj (by
    rw [← lookupL_may pk t ρ0 F hd hpk0 ρ h, e, lookupL_may pk t ρ0 F hd hpk0 ρ' h'])

theorem lookupL_pk (pk : Rho → M) (t : M) (ρ0 : Rho) (I : List Rho) (hpk0 : pk ρ0 = t)
    (v : M) (ρ : Rho) (h : lookupL pk t ρ0 I v = some ρ) : pk ρ = v := by
  unfold lookupL at h
  by_cases hv : v = t
  · rw [if_pos hv] at h
    rw [← Option.some.inj h, hpk0, hv]
  · rw [if_neg hv] at h
    simpa using List.find?_some h

/-- The lookup changes from I to E ++ I only at a key that a handle in E gives. -/
theorem lookupL_change (pk : Rho → M) (t : M) (ρ0 : Rho) (I E : List Rho) (v : M)
    (h : lookupL pk t ρ0 I v ≠ lookupL pk t ρ0 (E ++ I) v) : ∃ ρ ∈ E, pk ρ = v := by
  by_contra hc
  push_neg at hc
  apply h
  unfold lookupL
  by_cases hv : v = t
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv, List.reverse_append, List.find?_append]
    have hE : (E.reverse.find? fun ρ => decide (pk ρ = v)) = none :=
      List.find?_eq_none.mpr fun ρ hρ => by simpa using hc ρ (List.mem_reverse.mp hρ)
    rw [hE, Option.or_none]

/-- The redirection is injective for every I. -/
theorem scheme_redirect_injective (enc : Msg → Option M → MsgB) (pk : Rho → M) (t : M)
    (ρ0 : Rho) (I : List Rho) (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o') :
    Function.Injective (redir (W := W) (lookupL pk t ρ0 I) enc t) :=
  redir_injective _ enc t henc (by simp [lookupL])

/-- The game's system for the scheme: `pk ρ` and `s + s' ρ` are the key pair of a handle,
the real signer signs with them, and the reduction converts a base signature on ⟨μ, ρ⟩.
`step` adds a fresh tweak to a parent and `ok` says which handles may be parents.
The oracle's range is a type Ch of challenges that `ch` puts in the ring. -/
noncomputable def schemeSys (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) : Sys (M × MsgB × W) Ch Rho (R × L × W) Msg (L × M) where
  ρs := ρs
  cs := cs
  root := ρ0
  step := step
  ok := ok
  φ I := redir (lookupL pk t ρ0 I) enc t
  signR G ρ μ c := sign (ch ∘ G) A p rt rnd (pk ρ) (s + s' ρ) (enc μ none) c.1 c.2
  signS H ρ μ c :=
    conv A p rt rnd t (pk ρ) (s' ρ) (sign (ch ∘ H) A p rt rnd t s (enc μ (some (pk ρ))) c.1 c.2)

/-- The two signers agree on ρ0 and on handles in F when the keys of F are distinct. -/
theorem scheme_hsign (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) (F : List Rho) (hd : distinctKeys pk t ρ0 F)
    (hpk0 : pk ρ0 = t)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (H : M × MsgB × W → Ch) :
    ∀ ρ, (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs).may F ρ → ∀ μ c,
      (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs).signR
          (H ∘ (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs).φ F) ρ μ c
        = (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs).signS H ρ μ c := by
  intro ρ hρ μ c
  exact sign_sim_redir _ enc t henc (ch ∘ H) A p rt rnd (pk ρ) s (s' ρ) μ ρ c.1 c.2
    (lookupL_may pk t ρ0 F hd hpk0 ρ hρ)

/-- A hash query is redirected differently with I than with E ++ I only if the key it names
is one that a handle in E gives: this is the event `bad` counts. -/
theorem scheme_bad_query (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) (I E : List Rho) (x : M × MsgB × W)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (h : (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs).φ I x
      ≠ (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs).φ (E ++ I) x) :
    ∃ ρ ∈ E, pk ρ = kqOf enc t x := by
  obtain ⟨v, y, w⟩ := x
  rcases redir_change (lookupL pk t ρ0 I) (lookupL pk t ρ0 (E ++ I)) enc t henc (v, y, w) h
    with hl | ⟨hvt, m, v', hy, hd⟩
  · have hv : v ≠ t := by
      intro hvt
      exact hl (by simp [lookupL, hvt])
    obtain ⟨ρ, hρ, hp⟩ := lookupL_change pk t ρ0 I E v hl
    exact ⟨ρ, hρ, by rw [kqOf_ne enc t (v, y, w) hv]; exact hp⟩
  · have hvt : v = t := hvt
    have hy : y = enc m (some v') := hy
    obtain ⟨ρ, hρ, hp⟩ := lookupL_change pk t ρ0 I E v' hd
    exact ⟨ρ, hρ, by rw [hvt, hy, kqOf_pair enc t henc]; exact hp⟩

section counting
variable {Ω Out : Type} [Fintype Ω] [Fintype M] [Fintype MsgB] [Fintype W] [Fintype Ch]

/-- The counting inequality for the scheme. ω carries the key pair, the tweaks and the
signer's coins. The message encoding is injective and ρ0 gives the base key. A run is good if
the handles it ends with have distinct keys. -/
theorem scheme_until_bad (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (ρ0 : Rho) (t : Ω → M) (s : Ω → L) (pk : Ω → Rho → M)
    (s' : Ω → Rho → L) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (ρs : Ω → ℕ → Rho) (cs : Ω → ℕ → L × M)
    (a : Adv (M × MsgB × W) Ch Rho (R × L × W) Msg Out)
    (win : (M × MsgB × W → Ch) → Ω → Out × List Rho × List (Msg × Rho) → Prop)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (hpk0 : ∀ ω, pk ω ρ0 = t ω) :
    UntilBad'
      (fun ω => schemeSys ch A p rt rnd enc (t ω) (s ω) ρ0 (pk ω) (s' ω) step ok (ρs ω) (cs ω))
      a win
      (fun q => distinctKeys (pk q.2) (t q.2) ρ0
        (fin (schemeSys ch A p rt rnd enc (t q.2) (s q.2) ρ0 (pk q.2) (s' q.2) step ok
          (ρs q.2) (cs q.2)) q.1 a)) :=
  (until_bad _ a win _ fun q hg H =>
    scheme_hsign ch A p rt rnd enc (t q.2) (s q.2) ρ0 (pk q.2) (s' q.2) step ok (ρs q.2) (cs q.2)
      _ hg (hpk0 q.2) henc H).of_injective
    fun ω I => scheme_redirect_injective enc (pk ω) (t ω) ρ0 I henc

end counting

#print axioms scheme_until_bad
#print axioms scheme_bad_query
