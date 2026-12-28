/-
An instance of every hypothesis of `hd_all_retry` at once.

Two messages, two seeds, two challenges and the handles of `HandleModel.lean`, which are
infinitely many, over Z_5[x]/(x^2+1) with one row and one column. The sampler is rounding to
the nearest integer (`round_lo`, `round_hi`). What is degenerate: no mask and no tweak
coordinates, so P = 0, every tweak is 0 and every key is the account's, the matrix is 0, and
the adversary stops at once. `hd_all_retry_model` is `hd_all_retry` applied to it, so the
hypotheses hold together.
-/
import Joint
import HandleModel

open Finset Polynomial

set_option linter.defProp false

noncomputable section

/-- Rounding to the nearest integer sends a point of the inner cell of c to c. -/
theorem round_lo {δ : ℝ} (hδ : 0 < δ) (c : ℤ × ℤ) (y : ℝ × ℝ) (h : y ∈ cellM δ c) :
    (round y.1, round y.2) = c := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h
  refine Prod.ext ?_ ?_
  · show round y.1 = c.1
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> linarith
  · show round y.2 = c.2
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> linarith

/-- A point is in the outer cell of its rounding. -/
theorem round_hi {δ : ℝ} (hδ : 0 < δ) (y : ℝ × ℝ) : y ∈ cellP δ (round y.1, round y.2) := by
  have h1 := abs_le.mp (abs_sub_round y.1)
  have h2 := abs_le.mp (abs_sub_round y.2)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [h1.1, h1.2, h2.1, h2.2]

namespace Mdl

abbrev V := MV 5 (Fin 1 × Fin 2)

instance : Fintype V := inferInstanceAs (Fintype (Fin 1 × Fin 2 → ZMod 5))
instance : NeZero (5 / 2) := ⟨by decide⟩
instance : Fintype (MV (5 / 2) (Fin 1 × Fin 2)) :=
  inferInstanceAs (Fintype (Fin 1 × Fin 2 → ZMod (5 / 2)))

/-- The two challenges: 1 and -1. -/
def ch (c : Bool) : (ZMod 5)[X] := if c then X ^ 0 else -X ^ 0

theorem ch_inj : Function.Injective ch := by
  have h : (1 : (ZMod 5)[X]) ≠ -1 := by
    intro h
    have h2 := congrArg (fun p : (ZMod 5)[X] => p.coeff 0) h
    simp only [coeff_neg, coeff_one, ite_true] at h2
    revert h2
    decide
  intro a b hab
  cases a <;> cases b <;> simp only [ch, pow_zero] at hab <;> first
    | rfl
    | exact absurd hab h
    | exact absurd hab.symm h

def hG : ℝ := 1 / 2 ^ 127

def out (σ : ℝ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (round (ymap σ (pt hG z)).1, round (ymap σ (pt hG z)).2)

theorem hG_pos : 0 < hG := by unfold hG; positivity

def NG : ℕ := 2 ^ 127

theorem hNe : NG = 2 ^ 127 := rfl

theorem hNG : (NG : ℝ) * hG = 1 := by
  unfold hG NG
  push_cast
  field_simp
  norm_num

end Mdl

open Mdl in
set_option maxRecDepth 8000 in
/-- `hd_all_retry` at the instance. -/
def hd_all_retry_model :=
  hd_all_retry (q := 5) (N := 2) (k := 1) (ℓ := 1) (Pt := 2) (Pw := 2) (midt := 1) (midw := 1)
    (τ := 1) (Msg := Bool) (MsgB := Bool × Option V) (Rho := Hdl Bool) (Ch := Bool) (S := Bool)
    (Kx := Unit) (ι := Unit) (Qh := Unit) (Ch' := Unit) (K := Unit) (ιh := Unit) (P := 0)
    (g := Hdl.leaf) (ch := ch)
    (hch := fun c => ⟨fun _ => ch c, fun _ => ⟨0, by
      cases c <;> simp [ch]⟩, by simp⟩)
    (A := 0) (B := 0) (bs := 0) (be := 0)
    (hPt := by norm_num) (hmidt := rfl) (hqt := by norm_num)
    (hPw := by norm_num) (hmidw := rfl) (hqw := by norm_num)
    (enc := Prod.mk) (henc := fun _ _ _ _ h => Prod.mk.inj h)
    (ρ0 := Hdl.root) (t := fun _ => 0) (sk := fun _ => 0) (sP := fun _ => 0) (eP := fun _ => 0)
    (step := Hdl.node) (lvl := Hdl.lvl) (D := 1) (un := Hdl.un) (hun := Hdl.hun)
    (hD := Nat.zero_lt_one) (nk := fun _ _ => ()) (hbs := le_rfl) (hbe := le_rfl)
    (hsP := fun _ _ => (add_zero _).symm) (heP := fun _ _ => (add_zero _).symm)
    (hs0 := rfl) (he0 := rfl) (hlvl := Hdl.hlvl)
    (hG := hG) (σ2 := 4095) (δ := hG) (NG := NG) (out := out 4095)
    (hh := hG_pos) (hNe := hNe) (hNG := hNG)
    (hσ := le_rfl) (hσ41 := by norm_num) (hδ0 := hG_pos) (hδ := le_rfl)
    (hlo := fun c _ _ _ _ h => round_lo hG_pos c _ h)
    (hhi := fun _ _ _ _ => round_hi hG_pos _)
    (γ' := fun _ => (0, 0)) (c0 := Fin.elim0) (R := 0) (c0L := Fin.elim0)
    (hc0 := fun j => j.elim0) (d := (0, 0)) (n := 0) (ns := 0) (qh := 0) (mk := 2)
    (x0 := true) (hkP := Nat.zero_le _) (hk := by norm_num)
    (aH := fun _ => AdvH.done true Hdl.root (0, 0, 0))
    (hgood := fun _ => by simp)
    (hpk0 := fun _ => by simp [pkU])
    (hfit := fun _ _ => trivial) (hq := fun _ _ => trivial) (hs := fun _ _ => trivial)
    (qH := 0) (hqH := fun _ => trivial)
    (xs := fun _ _ => ()) (hx := fun _ _ _ _ => Subsingleton.elim _ _)
    (hpt := fun _ _ _ _ _ => Subsingleton.elim _ _)
    (e0 := fun _ => 0) (ht := fun _ => by simp)
    (w0 := 0) (hinj := ch_inj)
    (Ja := Empty) (Jb := Empty) (e := Equiv.equivOfIsEmpty _ _)
    (Rm := fun _ => 0) (Em := fun _ => 0) (i1 := Empty.elim) (i2 := Empty.elim)
    (hE1 := fun _ j => j.elim) (hE2 := fun _ j => j.elim) (hγ := fun _ => rfl)
    (H := 0) (hH := by norm_num)
    (σt2 := 4095) (outT := out 4095) (hσt := le_rfl) (hσt41 := by norm_num)
    (hloT := fun c _ _ _ _ h => round_lo hG_pos c _ h)
    (hhiT := fun _ _ _ _ => round_hi hG_pos _)
    (Ta := Empty) (Tb := Empty) (Cc := Unit) (emb := fun _ x => (x.elim Empty.elim Empty.elim))
    (cS := 2) (hemb := fun _ => le_trans (card_le_univ _) (by simp))
    (Rt := fun _ => 0) (Et := fun _ => 0) (j1 := Empty.elim) (j2 := Empty.elim)
    (hEt1 := fun _ j => j.elim) (hEt2 := fun _ j => j.elim)
    (hgs := fun _ => rfl) (hge := fun _ => rfl)
    (cc := fun _ => ()) (fk := fun _ => ()) (hfk := fun _ _ _ => rfl)
    (hcc := fun _ => le_trans (card_le_univ _) (by simp))
    (E := Unit) (Rr := 0) (acc := fun _ _ _ _ _ => True) (ex := fun _ _ _ i => i.elim0)
    (pc := 0) (hp := fun _ _ _ _ => by simp)

end

#print axioms hd_all_retry_model
