/-
The redirection of hash queries with a message type of its own for the base scheme.

A game message goes into the base messages by `inj`, and `enc m ρ` is the base message ⟨m, ρ⟩.
`redir` swaps a query at a key the lookup knows, with a game message, and the query at the base
key with the pair as its message, and leaves every other query alone. `redir_involutive`: it
is its own inverse, so it is injective on a finite query type, with hypotheses on `enc` that
a finite type of base messages can meet: the pair gives the message and the key, and is not a
game message.
-/
import Thm3

open Classical

noncomputable section

variable {M W Msg MsgB Rho : Type}

/-- Where a hash query goes. -/
def redir (lookup : M → Option Rho) (pk : Rho → M) (inj : Msg → MsgB) (enc : Msg → Rho → MsgB)
    (t : M) (q : M × MsgB × W) : M × MsgB × W :=
  if h : ∃ m ρ, lookup q.1 = some ρ ∧ q.2.1 = inj m then
    (t, enc h.choose h.choose_spec.choose, q.2.2)
  else if h : q.1 = t ∧ ∃ m ρ, lookup (pk ρ) = some ρ ∧ q.2.1 = enc m ρ then
    (pk h.2.choose_spec.choose, inj h.2.choose, q.2.2)
  else q

variable (lookup : M → Option Rho) (pk : Rho → M) (inj : Msg → MsgB) (enc : Msg → Rho → MsgB)
  (t : M)

/-- A query at a key the lookup knows goes to the base key with the pair as the message. -/
theorem redir_inj (hinj : Function.Injective inj) (v : M) (ρ : Rho) (hv : lookup v = some ρ)
    (m : Msg) (w : W) : redir lookup pk inj enc t (v, inj m, w) = (t, enc m ρ, w) := by
  have h : ∃ m' ρ', lookup (v, inj m, w).1 = some ρ' ∧ (v, inj m, w).2.1 = inj m' :=
    ⟨m, ρ, hv, rfl⟩
  unfold redir
  rw [dite_eq_left h]
  have h1 := h.choose_spec.choose_spec
  have e1 : h.choose_spec.choose = ρ := Option.some.inj (h1.1.symm.trans hv)
  have e2 : h.choose = m := (hinj h1.2).symm
  rw [e1, e2]

/-- The query at the base key with the pair as the message goes back. -/
theorem redir_enc (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ pk ρ = pk ρ')
    (hne : ∀ m m' ρ, enc m ρ ≠ inj m') (ρ : Rho) (hv : lookup (pk ρ) = some ρ) (m : Msg)
    (w : W) : redir lookup pk inj enc t (t, enc m ρ, w) = (pk ρ, inj m, w) := by
  have h0 : ¬ ∃ m' ρ', lookup (t, enc m ρ, w).1 = some ρ' ∧ (t, enc m ρ, w).2.1 = inj m' := by
    rintro ⟨m', ρ', -, h⟩
    exact hne _ _ _ h
  have h : (t, enc m ρ, w).1 = t
      ∧ ∃ m' ρ', lookup (pk ρ') = some ρ' ∧ (t, enc m ρ, w).2.1 = enc m' ρ' :=
    ⟨rfl, m, ρ, hv, rfl⟩
  unfold redir
  rw [dite_eq_right h0, dite_eq_left h]
  have h1 := h.2.choose_spec.choose_spec
  obtain ⟨e1, e2⟩ := henc _ _ _ _ h1.2
  exact Prod.ext e2.symm (Prod.ext (congrArg inj e1.symm) rfl)

/-- The redirection is its own inverse. -/
theorem redir_involutive (hinj : Function.Injective inj)
    (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ pk ρ = pk ρ')
    (hne : ∀ m m' ρ, enc m ρ ≠ inj m') (hpk : ∀ v ρ, lookup v = some ρ → pk ρ = v) :
    Function.Involutive (redir (W := W) lookup pk inj enc t) := by
  rintro ⟨v, x, w⟩
  by_cases h1 : ∃ m ρ, lookup v = some ρ ∧ x = inj m
  · obtain ⟨m, ρ, hv, rfl⟩ := h1
    rw [redir_inj lookup pk inj enc t hinj v ρ hv m w,
      redir_enc lookup pk inj enc t henc hne ρ (by rw [hpk v ρ hv]; exact hv) m w, hpk v ρ hv]
  · by_cases h2 : v = t ∧ ∃ m ρ, lookup (pk ρ) = some ρ ∧ x = enc m ρ
    · obtain ⟨rfl, m, ρ, hv, rfl⟩ := h2
      rw [redir_enc lookup pk inj enc v henc hne ρ hv m w,
        redir_inj lookup pk inj enc v hinj (pk ρ) ρ hv m w]
    · have e : redir lookup pk inj enc t (v, x, w) = (v, x, w) := by
        unfold redir
        rw [dite_eq_right h1, dite_eq_right h2]
      rw [e, e]

theorem redir_injective (hinj : Function.Injective inj)
    (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ pk ρ = pk ρ')
    (hne : ∀ m m' ρ, enc m ρ ≠ inj m') (hpk : ∀ v ρ, lookup v = some ρ → pk ρ = v) :
    Function.Injective (redir (W := W) lookup pk inj enc t) :=
  (redir_involutive lookup pk inj enc t hinj henc hne hpk).injective

/-- The hypotheses on `enc` have a model with finitely many base messages: a base message is
a game message or a game message with a key. -/
theorem redir_model (pk : Rho → M) :
    Function.Injective (Sum.inl : Msg → Msg ⊕ Msg × M)
      ∧ (∀ m m' ρ ρ', (Sum.inr (m, pk ρ) : Msg ⊕ Msg × M) = Sum.inr (m', pk ρ')
          → m = m' ∧ pk ρ = pk ρ')
      ∧ ∀ m m' ρ, (Sum.inr (m, pk ρ) : Msg ⊕ Msg × M) ≠ Sum.inl m' :=
  ⟨Sum.inl_injective, fun _ _ _ _ h => Prod.mk.inj (Sum.inr.inj h), fun _ _ _ h => by cases h⟩

end

#print axioms redir_involutive
#print axioms redir_model
