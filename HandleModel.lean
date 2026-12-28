import Kdf

/-!
A model of the handle hypotheses of `hd_all_retry`: `step`, `un`, `lvl`, `sP`, `eP`, `g` and
the chain code of a node key, with `hun`, `hlvl`, `hsP`, `heP`, `hs0`, `he0`, `hD` and `hfk`
holding by definition.

A handle is the account, a fresh tweak, or a parent with one more handle added. The type is not
finite, and no type with `hlvl` is (`not_finite`), which is why the statements do not ask
`[Fintype Rho]`.
-/

/-- Handles over seeds `S`. -/
inductive Hdl (S : Type) : Type
  | root : Hdl S
  | leaf : S → Hdl S
  | node : Hdl S → Hdl S → Hdl S

namespace Hdl

variable {S L M Cc T X : Type} [AddCommMonoid L] [AddCommMonoid M]

/-- The number of steps from the account. -/
def lvl : Hdl S → ℕ
  | root => 0
  | leaf _ => 0
  | node a _ => lvl a + 1

/-- What a step added. -/
def un (_ : Hdl S) : Hdl S → Hdl S
  | node _ b => b
  | x => x

/-- The sum of the tweaks on the way to a handle, for the tweak `s` of a seed. -/
def tw (s : S → L) : Hdl S → L
  | root => 0
  | leaf y => s y
  | node a b => tw s a + tw s b

/-- The chain code of a handle is that of its last tweak, and `c0` for the account. -/
def cc (c : S → Cc) (c0 : Cc) : Hdl S → Cc
  | root => c0
  | leaf y => c y
  | node _ b => cc c c0 b

/-- A node key: the chain code and an identifier `tr` of the key. -/
def nk (c : S → Cc) (c0 : Cc) (tr : X → Hdl S → T) (key : X) (ρ : Hdl S) : Cc × T :=
  (cc c c0 ρ, tr key ρ)

theorem hun (a b : Hdl S) : un a (node a b) = b := rfl

theorem hlvl (a b : Hdl S) : lvl (node a b) = lvl a + 1 := rfl

theorem hD {D : ℕ} (h : 0 < D) : lvl (root : Hdl S) < D := h

theorem hsP (s : S → L) (a b : Hdl S) : tw s (node a b) = tw s a + tw s b := rfl

theorem hs0 (s : S → L) : tw s (root : Hdl S) = 0 := rfl

/-- `hgs` and `hge` are then about the tweak of a seed alone. -/
theorem tw_leaf (s : S → L) (y : S) : tw s (leaf y) = s y := rfl

theorem hfk (c : S → Cc) (c0 : Cc) (tr : X → Hdl S → T) (key : X) (par : Hdl S) (y : S) :
    (nk c c0 tr key (node par (leaf y))).1 = c y := rfl

/-- A handle of every level, so no finite type carries `hlvl`. -/
theorem not_finite : ¬ Finite (Hdl S) := by
  intro h
  have key : ∀ n : ℕ, ∃ a : Hdl S, lvl a = n := by
    intro n
    induction n with
    | zero => exact ⟨root, rfl⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨node a a, by rw [hlvl, ha]⟩
  have hs : Function.Surjective (lvl : Hdl S → ℕ) := key
  have : Finite ℕ := Finite.of_surjective _ hs
  exact _root_.not_finite ℕ

end Hdl

#print axioms Hdl.not_finite
