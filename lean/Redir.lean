/-
The redirection of hash queries, with a message type of its own for the base scheme.

`enc m none` is the game message m as a base message and `enc m (some v)` is the pair of m and
the key v. `redir` swaps a query at a key the lookup knows, with a game message, and the query
at the base key with the pair as its message, and leaves every other query alone.
`redir_involutive`: it is its own inverse, so it is injective. The hypothesis on `enc` is that
it is injective, which `enc_model` meets with finitely many base messages. `redir_change`: two
lookups redirect a query differently only if they differ at its key, or at the key its message
names.
-/
import Thm3

open Classical

noncomputable section

variable {R L M W Msg MsgB Rho : Type}

/-- Where a hash query goes. -/
def redir (lookup : M → Option Rho) (enc : Msg → Option M → MsgB) (t : M)
    (q : M × MsgB × W) : M × MsgB × W :=
  if h : lookup q.1 ≠ none ∧ ∃ m, q.2.1 = enc m none then
    (t, enc h.2.choose (some q.1), q.2.2)
  else if h : q.1 = t ∧ ∃ m v, lookup v ≠ none ∧ q.2.1 = enc m (some v) then
    (h.2.choose_spec.choose, enc h.2.choose none, q.2.2)
  else q

/-- The key a query names: the one in its message for a query at the base key with a pair,
and its own key otherwise. -/
def kqOf (enc : Msg → Option M → MsgB) (t : M) (q : M × MsgB × W) : M :=
  if h : q.1 = t ∧ ∃ m v, q.2.1 = enc m (some v) then h.2.choose_spec.choose else q.1

variable (lookup lookup' : M → Option Rho) (enc : Msg → Option M → MsgB) (t : M)

/-- A query at a key the lookup knows goes to the base key with the pair as the message. -/
theorem redir_none (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (v : M) (hv : lookup v ≠ none) (m : Msg) (w : W) :
    redir lookup enc t (v, enc m none, w) = (t, enc m (some v), w) := by
  have h : lookup (v, enc m none, w).1 ≠ none ∧ ∃ m', (v, enc m none, w).2.1 = enc m' none :=
    ⟨hv, m, rfl⟩
  unfold redir
  rw [dite_eq_left h]
  have e2 : h.2.choose = m := (henc _ _ _ _ h.2.choose_spec).1.symm
  rw [e2]

/-- The query at the base key with the pair as the message goes back. -/
theorem redir_some (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (v : M) (hv : lookup v ≠ none) (m : Msg) (w : W) :
    redir lookup enc t (t, enc m (some v), w) = (v, enc m none, w) := by
  have h0 : ¬ (lookup (t, enc m (some v), w).1 ≠ none
      ∧ ∃ m', (t, enc m (some v), w).2.1 = enc m' none) := by
    rintro ⟨-, m', h⟩
    have := (henc _ _ _ _ h).2
    simp at this
  have h : (t, enc m (some v), w).1 = t
      ∧ ∃ m' v', lookup v' ≠ none ∧ (t, enc m (some v), w).2.1 = enc m' (some v') :=
    ⟨rfl, m, v, hv, rfl⟩
  unfold redir
  rw [dite_eq_right h0, dite_eq_left h]
  obtain ⟨e1, e2⟩ := henc _ _ _ _ h.2.choose_spec.choose_spec.2
  exact Prod.ext (Option.some.inj e2).symm
    (Prod.ext (congrArg (fun x => enc x none) e1.symm) rfl)

/-- Any other query stays. -/
theorem redir_else (v : M) (x : MsgB) (w : W)
    (h1 : ¬ (lookup v ≠ none ∧ ∃ m, x = enc m none))
    (h2 : ¬ (v = t ∧ ∃ m v', lookup v' ≠ none ∧ x = enc m (some v'))) :
    redir lookup enc t (v, x, w) = (v, x, w) := by
  unfold redir
  rw [dite_eq_right h1, dite_eq_right h2]

/-- The redirection is its own inverse when the lookup knows the base key. -/
theorem redir_involutive (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ht : lookup t ≠ none) : Function.Involutive (redir (W := W) lookup enc t) := by
  rintro ⟨v, x, w⟩
  by_cases h1 : lookup v ≠ none ∧ ∃ m, x = enc m none
  · obtain ⟨hv, m, rfl⟩ := h1
    rw [redir_none lookup enc t henc v hv m w, redir_some lookup enc t henc v hv m w]
  · by_cases h2 : v = t ∧ ∃ m v', lookup v' ≠ none ∧ x = enc m (some v')
    · obtain ⟨rfl, m, v', hv, rfl⟩ := h2
      rw [redir_some lookup enc v henc v' hv m w, redir_none lookup enc v henc v' hv m w]
    · rw [redir_else lookup enc t v x w h1 h2, redir_else lookup enc t v x w h1 h2]

theorem redir_injective (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ht : lookup t ≠ none) : Function.Injective (redir (W := W) lookup enc t) :=
  (redir_involutive lookup enc t henc ht).injective

/-- The redirected oracle at a key the lookup knows. -/
theorem redir_apply {C : Type*} (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (H : M × MsgB × W → C) (v : M) (ρ : Rho) (hv : lookup v = some ρ) (m : Msg) (w : W) :
    (H ∘ redir lookup enc t) (v, enc m none, w) = H (t, enc m (some v), w) := by
  rw [Function.comp_apply, redir_none lookup enc t henc v (by rw [hv]; simp) m w]

/-- Two lookups redirect a query differently only if they differ at its key, or it is at the
base key with a pair and they differ at the key of the pair. -/
theorem redir_change (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (x : M × MsgB × W) (h : redir lookup enc t x ≠ redir lookup' enc t x) :
    lookup x.1 ≠ lookup' x.1
      ∨ (x.1 = t ∧ ∃ m v, x.2.1 = enc m (some v) ∧ lookup v ≠ lookup' v) := by
  obtain ⟨v, x, w⟩ := x
  by_contra hc
  push Not at hc
  obtain ⟨hl, hd⟩ := hc
  apply h
  have hl : lookup v = lookup' v := hl
  by_cases h1 : lookup v ≠ none ∧ ∃ m, x = enc m none
  · obtain ⟨hv, m, rfl⟩ := h1
    rw [redir_none lookup enc t henc v hv m w, redir_none lookup' enc t henc v (hl ▸ hv) m w]
  · have h1' : ¬ (lookup' v ≠ none ∧ ∃ m, x = enc m none) := by rwa [← hl]
    by_cases h2 : v = t ∧ ∃ m v', lookup v' ≠ none ∧ x = enc m (some v')
    · obtain ⟨rfl, m, v', hv, rfl⟩ := h2
      rw [redir_some lookup enc v henc v' hv m w,
        redir_some lookup' enc v henc v' (hd rfl m v' rfl ▸ hv) m w]
    · have h2' : ¬ (v = t ∧ ∃ m v', lookup' v' ≠ none ∧ x = enc m (some v')) := by
        rintro ⟨rfl, m, v', hv, rfl⟩
        exact h2 ⟨rfl, m, v', (hd rfl m v' rfl).symm ▸ hv, rfl⟩
      rw [redir_else lookup enc t v x w h1 h2, redir_else lookup' enc t v x w h1' h2']

/-- The key a query at the base key with a pair names is the pair's. -/
theorem kqOf_pair (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (m : Msg) (v : M) (w : W) : kqOf enc t (t, enc m (some v), w) = v := by
  have h : (t, enc m (some v), w).1 = t
      ∧ ∃ m' v', (t, enc m (some v), w).2.1 = enc m' (some v') := ⟨rfl, m, v, rfl⟩
  unfold kqOf
  rw [dite_eq_left h]
  exact (Option.some.inj (henc _ _ _ _ h.2.choose_spec.choose_spec).2).symm

theorem kqOf_ne (q : M × MsgB × W) (h : q.1 ≠ t) : kqOf enc t q = q.1 := by
  unfold kqOf
  rw [dite_eq_right fun hh => h hh.1]

/-- A message not signed under a key was not asked of the base signer with that key. -/
theorem fresh_pair (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (asked : Set (Msg × M)) (μ : Msg) (v : M) (hμ : (μ, v) ∉ asked) :
    enc μ (some v) ∉ {x | ∃ m ∈ asked, x = enc m.1 (some m.2)} := by
  rintro ⟨m, hm, h⟩
  obtain ⟨e1, e2⟩ := henc _ _ _ _ h
  exact hμ (by rw [e1, Option.some.inj e2]; exact hm)

/-- `sign_sim` for the redirected oracle: what `Game.ident` asks of the two signers. -/
theorem sign_sim_redir [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup W] (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (H : M × MsgB × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (tρ : M) (s s' : L) (μ : Msg) (ρ : Rho) (r : L) (e₂ : M) (hv : lookup tρ = some ρ) :
    sign (H ∘ redir lookup enc t) A p rt rnd tρ (s + s') (enc μ none) r e₂
      = conv A p rt rnd t tρ s' (sign H A p rt rnd t s (enc μ (some tρ)) r e₂) :=
  sign_sim H _ A p rt rnd t tρ s s' (enc μ none) (enc μ (some tρ)) r e₂
    (fun w => redir_apply lookup enc t henc H tρ ρ hv μ w)

/-- The hypothesis on `enc` has a model with finitely many base messages when the game's
messages and the keys are finitely many: a base message is a game message, alone or with a
key. -/
theorem enc_model (m m' : Msg) (o o' : Option M)
    (h : ((m, o) : Msg × Option M) = (m', o')) : m = m' ∧ o = o' :=
  Prod.mk.inj h

end

#print axioms redir_involutive
#print axioms redir_change
#print axioms sign_sim_redir
