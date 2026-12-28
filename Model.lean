/-
An instance of every hypothesis of `hd_all_retry` at once.

Two messages, two seeds, two challenges and the handles of `HandleModel.lean`, which are
infinitely many, over Z_5[x]/(x^2+1) with one row and one column and the identity as the
matrix. The sampler is rounding to the nearest integer (`round_lo`, `round_hi`). A signature
has one mask pair, which is the error part, and a seed's tweak is the error from the
sampler's output at one of two grid points, so tweaks add up along a path. The adversary asks
one signature and stops. The secret is the vector of ones and the key is the same vector, with
no error. The retry has one further attempt. What stays degenerate: the secret parts of
masks and tweaks are 0, every signature is accepted and every bound on counts is the
trivial one. `hd_all_retry_model` is `hd_all_retry` applied to it, so the hypotheses hold together.
-/
import Joint
import HandleModel

open Finset Polynomial

set_option linter.defProp false
set_option maxRecDepth 8000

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

theorem hG4 : hG ≤ 1 / 4 := by unfold hG; norm_num

theorem hN4 : (4 : ℤ) ≤ (NG : ℤ) := by unfold NG; norm_num

attribute [irreducible] NG hG

theorem mem_box (a : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ 2) : ((a, 0) : ℤ × ℤ) ∈ box NG := by
  have hN := hN4
  show ((a, 0) : ℤ × ℤ) ∈ Finset.Ico (-(NG : ℤ)) NG ×ˢ Finset.Ico (-(NG : ℤ)) NG
  simp only [Finset.mem_product, Finset.mem_Ico]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem mem_disc (a : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ 2) : ((a, 0) : ℤ × ℤ) ∈ discPts hG NG := by
  have hG4 := hG4
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast h1
  have ha2 : (a : ℝ) ≤ 2 := by exact_mod_cast h2
  have hp := hG_pos
  have e : nsq (pt hG (a, 0)) = (a * hG) ^ 2 := by simp [nsq, pt]
  refine Finset.mem_filter.mpr ⟨mem_box a h1 h2, ?_, ?_⟩
  · rw [e]; positivity
  · rw [e]
    have : (a : ℝ) * hG ≤ 1 / 2 := by nlinarith
    nlinarith [mul_pos (lt_of_lt_of_le one_pos ha1) hp]

/-- Two draws of the sampler. -/
def p1 : Pts hG NG := ⟨(1, 0), mem_disc 1 le_rfl (by norm_num)⟩
def p2 : Pts hG NG := ⟨(2, 0), mem_disc 2 (by norm_num) le_rfl⟩
def b1 : Box NG := ⟨(1, 0), mem_box 1 le_rfl (by norm_num)⟩

theorem acc1 : firstAcc (R := 1) (decG hG NG) (fun _ => b1) = some p1 := by
  have h := mem_disc 1 le_rfl (by norm_num)
  simp [firstAcc, decG, b1, p1, h]

/-- An error vector from one pair: its two coordinates. -/
def Em (b : Unit → ℤ × ℤ) : V := fun i => if i.2 = 0 then ((b ()).1 : ZMod 5) else (b ()).2

/-- The tweak of a seed: the error from the sampler's output at the seed's draw. -/
def tE (y : Bool) : V := Em fun _ => out 4095 (if y then p1 else p2).1

/-- The first signer attempt's masks: no secret part, the error from the one pair. -/
def gam (g : Fin 1 → ℤ × ℤ) : V × V := (0, Em fun _ => g 0)

/-- The account's secret, which with A the identity and no error is its key. -/
def s1 : V := fun _ => 1

end Mdl

open Mdl in
set_option maxRecDepth 8000 in
/-- `hd_all_retry` at the instance. -/
def hd_all_retry_model :=
  hd_all_retry (q := 5) (N := 2) (k := 1) (ℓ := 1) (Pt := 2) (Pw := 2) (midt := 1) (midw := 1)
    (τ := 1) (Msg := Bool) (MsgB := Bool × Option V) (Rho := Hdl Bool) (Ch := Bool) (S := Bool)
    (Kx := Unit) (ι := Unit) (Qh := Unit) (Ch' := Unit) (K := Unit) (ιh := Unit) (P := 1)
    (g := Hdl.leaf) (ch := ch)
    (hch := fun c => ⟨fun _ => ch c, fun _ => ⟨0, by
      cases c <;> simp [ch]⟩, by simp⟩)
    (A := LinearMap.id) (B := 0) (bs := 0) (be := ∑ y, ‖tE y‖)
    (hPt := by norm_num) (hmidt := rfl) (hqt := by norm_num)
    (hPw := by norm_num) (hmidw := rfl) (hqw := by norm_num)
    (enc := Prod.mk) (henc := fun _ _ _ _ h => Prod.mk.inj h)
    (ρ0 := Hdl.root) (t := fun _ => s1) (sk := fun _ => s1) (sP := fun _ => 0)
    (eP := Hdl.tw tE)
    (step := Hdl.node) (lvl := Hdl.lvl) (D := 1) (un := Hdl.un) (hun := Hdl.hun)
    (hD := Nat.zero_lt_one) (nk := fun _ _ => ()) (hbs := le_rfl)
    (hbe := Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (hsP := fun _ _ => (add_zero _).symm) (heP := Hdl.hsP tE)
    (hs0 := rfl) (he0 := Hdl.hs0 tE) (hlvl := Hdl.hlvl)
    (hG := hG) (σ2 := 4095) (δ := hG) (NG := NG) (out := out 4095)
    (hh := hG_pos) (hNe := hNe) (hNG := hNG)
    (hσ := le_rfl) (hσ41 := by norm_num) (hδ0 := hG_pos) (hδ := le_rfl)
    (hlo := fun c _ _ _ _ h => round_lo hG_pos c _ h)
    (hhi := fun _ _ _ _ => round_hi hG_pos _)
    (γ' := gam) (c0 := fun _ => p1) (R := 1) (c0L := fun _ _ => b1)
    (hc0 := fun _ => acc1) (d := (0, 0)) (n := 1) (ns := 1) (qh := 1) (mk := 2)
    (x0 := true) (hkP := by norm_num) (hk := by norm_num)
    (aH := fun _ => AdvH.sign true Hdl.root fun _ => AdvH.done false Hdl.root (0, 0, 0))
    (hgood := fun y => ⟨by simp, Finset.single_le_sum (f := fun y => ‖tE y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ y)⟩)
    (hpk0 := fun _ => by simp [pkU, Hdl.tw])
    (hfit := fun _ _ _ => trivial) (hq := fun _ _ _ => trivial) (hs := fun _ _ _ => trivial)
    (qH := 0) (hqH := fun _ _ => trivial)
    (xs := fun _ _ => ()) (hx := fun _ _ _ _ => Subsingleton.elim _ _)
    (hpt := fun _ _ _ _ _ => Subsingleton.elim _ _)
    (e0 := fun _ => 0) (ht := fun _ => by simp)
    (w0 := 0) (hinj := ch_inj)
    (Ja := Empty) (Jb := Unit)
    (e := (Equiv.emptySum Empty Unit).trans (Equiv.ofUnique Unit (Fin 1)))
    (Rm := fun _ => 0) (Em := Em) (i1 := fun _ => (0, 0)) (i2 := fun _ => (0, 1))
    (hE1 := fun _ _ => by simp [Em]) (hE2 := fun _ _ => by simp [Em])
    (hγ := fun g => by
      simp only [gam]
      exact congrArg (Prod.mk 0) (congrArg Em (funext fun j =>
        congrArg g (Subsingleton.elim _ _))))
    (H := 0) (hH := by norm_num)
    (σt2 := 4095) (outT := out 4095) (hσt := le_rfl) (hσt41 := by norm_num)
    (hloT := fun c _ _ _ _ h => round_lo hG_pos c _ h)
    (hhiT := fun _ _ _ _ => round_hi hG_pos _)
    (Ta := Empty) (Tb := Unit) (Cc := Unit)
    (emb := fun y _ => if y then p1 else p2)
    (cS := 2) (hemb := fun _ => le_trans (card_le_univ _) (by simp))
    (Rt := fun _ => 0) (Et := Em) (j1 := fun _ => (0, 0)) (j2 := fun _ => (0, 1))
    (hEt1 := fun _ _ => by simp [Em]) (hEt2 := fun _ _ => by simp [Em])
    (hgs := fun _ => rfl) (hge := fun _ => rfl)
    (cc := fun _ => ()) (fk := fun _ => ()) (hfk := fun _ _ _ => rfl)
    (hcc := fun _ => le_trans (card_le_univ _) (by simp))
    (E := Unit) (Rr := 1) (acc := fun _ _ _ _ _ => True) (ex := fun _ _ _ _ => gam fun _ => (1, 0))
    (pc := 0) (hp := fun _ _ _ _ => by simp)

end

#print axioms hd_all_retry_model
