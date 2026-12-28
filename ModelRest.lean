/-
Instances of the statements that neither `Model.lean` nor `ModelWalk.lean` reaches.

The proof of `hd_all_retry` goes down through `hd_all_seed`, `hd_all_mu`, `hd_all`, `hd_kdf` and
`hd_final2`, so the instance of `Model.lean` holds of those. `hd_kdf_hard`, `hd_ckd_loop`,
`hd_ckd_any` and `hd_final` are beside that chain, and `hd_ckd_loop` goes down through
`hd_ckd_grid`, `hd_ckd_draw` and `hd_ckd`. These are the same small instance for each of the
four: two messages, two seeds, two challenges, two coins and the handles of `HandleModel.lean`
over Z_5[x]/(x^2+1), with the counts the trivial ones and 1 for the chance of one commitment.
-/
import Model
import KdfHard
import Ckd
import CkdLoop
import Asm

open Finset Polynomial

set_option linter.defProp false

noncomputable section

open Mdl in
set_option maxRecDepth 8000 in
/-- `hd_kdf_hard` at the instance. -/
def hd_kdf_hard_model :=
  hd_kdf_hard (q := 5) (N := 2) (k := 1) (ℓ := 1) (Pt := 2) (Pw := 2) (midt := 1) (midw := 1)
    (τ := 1) (Msg := Bool) (MsgB := Bool × Option V) (Rho := Hdl Bool) (Ch := Bool)
    (S := Bool) (Coin := Bool) (Kx := Unit) (ι := Unit)
    (Qh := Unit) (Ch' := Unit) (K := Unit) (ιh := Unit)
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
    (γ := fun c => gam fun _ => if c then (1, 0) else (0, 0)) (c0 := true)
    (n := 1) (ns := 1) (qh := 1) (m := 2) (mc := 2) (x0 := true)
    (aH := fun _ => AdvH.sign true Hdl.root fun _ => AdvH.done false Hdl.root (0, 0, 0))
    (hgood := fun y => ⟨by simp, Finset.single_le_sum (f := fun y => ‖tE y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ y)⟩)
    (hpk0 := fun _ => by simp [pkU, Hdl.tw])
    (hm := fun _ _ _ => le_trans (card_le_univ _) (by simp))
    (hmc := fun _ => le_trans (card_le_univ _) (by simp))
    (hfit := fun _ _ _ => trivial) (hq := fun _ _ _ => trivial) (hs := fun _ _ _ => trivial)
    (qH := 0) (hqH := fun _ _ => trivial)
    (xs := fun _ _ => ()) (hx := fun _ _ _ _ => Subsingleton.elim _ _)
    (hpt := fun _ _ _ _ _ => Subsingleton.elim _ _)
    (e0 := fun _ => 0) (ht := fun _ => by simp)
    (w0 := 0) (hinj := ch_inj)

open Mdl in
set_option maxRecDepth 8000 in
/-- `hd_ckd_any` at the instance, with n = n0 + D for one derivation and one step. -/
def hd_ckd_any_model :=
  hd_ckd_any (q := 5) (N := 2) (k := 1) (ℓ := 1) (Pt := 2) (Pw := 2) (midt := 1) (midw := 1)
    (τ := 1) (Msg := Bool) (MsgB := Bool × Option V) (Rho := Hdl Bool) (Ch := Bool) (Ω0 := Unit)
    (S := Bool) (Coin := Bool) (ι := Unit)
    (g := Hdl.leaf) (ch := ch)
    (hch := fun c => ⟨fun _ => ch c, fun _ => ⟨0, by
      cases c <;> simp [ch]⟩, by simp⟩)
    (A := LinearMap.id) (B := 0) (bs := 0) (be := ∑ y, ‖tE y‖)
    (hPt := by norm_num) (hmidt := rfl) (hqt := by norm_num)
    (hPw := by norm_num) (hmidw := rfl) (hqw := by norm_num)
    (enc := Prod.mk) (henc := fun _ _ _ _ h => Prod.mk.inj h)
    (ρ0 := Hdl.root) (t := fun _ => s1) (sk := fun _ => s1) (sP := fun _ => 0)
    (eP := Hdl.tw tE)
    (step := Hdl.node) (lvl := Hdl.lvl) (D := 1) (hbs := le_rfl)
    (hbe := Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (hsP := fun _ _ => (add_zero _).symm) (heP := Hdl.hsP tE)
    (hs0 := rfl) (he0 := Hdl.hs0 tE) (hlvl := Hdl.hlvl)
    (γ := fun c => gam fun _ => if c then (1, 0) else (0, 0)) (c0 := true)
    (n := 2) (ns := 1) (qh := 1) (m := 2) (mc := 2) (x0 := true)
    (aK := fun _ => AdvK.sign true [] fun _ => AdvK.done false [] (0, 0, 0))
    (hgood := fun y => ⟨by simp, Finset.single_le_sum (f := fun y => ‖tE y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ y)⟩)
    (hpk0 := fun _ => by simp [pkU, Hdl.tw])
    (hm := fun _ _ _ => le_trans (card_le_univ _) (by simp))
    (hmc := fun _ => le_trans (card_le_univ _) (by simp))
    (n0 := 1) (hn := rfl)
    (hfit := fun _ _ => trivial) (hq := fun _ _ => trivial) (hs := fun _ _ => trivial)
    (e0 := fun _ => 0) (ht := fun _ => by simp)
    (w0 := 0) (hinj := ch_inj)

open Mdl in
set_option maxRecDepth 8000 in
/-- `hd_final` at the instance, with `ok` the cap on the level. -/
def hd_final_model :=
  hd_final (q := 5) (N := 2) (k := 1) (ℓ := 1) (Pt := 2) (Pw := 2) (midt := 1) (midw := 1)
    (τ := 1) (Msg := Bool) (MsgB := Bool × Option V) (Rho := Hdl Bool) (Ch := Bool) (Ω0 := Unit)
    (S := Bool) (Coin := Bool)
    (g := Hdl.leaf) (ch := ch)
    (hch := fun c => ⟨fun _ => ch c, fun _ => ⟨0, by
      cases c <;> simp [ch]⟩, by simp⟩)
    (A := LinearMap.id) (B := 0) (bs := 0) (be := ∑ y, ‖tE y‖)
    (hPt := by norm_num) (hmidt := rfl) (hqt := by norm_num)
    (hPw := by norm_num) (hmidw := rfl) (hqw := by norm_num)
    (enc := Prod.mk) (henc := fun _ _ _ _ h => Prod.mk.inj h)
    (ρ0 := Hdl.root) (t := fun _ => s1) (sk := fun _ => s1) (sP := fun _ => 0)
    (eP := Hdl.tw tE)
    (step := Hdl.node) (ok := fun I par => (par = Hdl.root ∨ par ∈ I) ∧ Hdl.lvl par < 1)
    (lvl := Hdl.lvl) (D := 1) (hbs := le_rfl)
    (hbe := Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (hsP := fun _ _ => (add_zero _).symm) (heP := Hdl.hsP tE)
    (hs0 := rfl) (he0 := Hdl.hs0 tE) (hlvl := Hdl.hlvl)
    (hok := fun _ _ h => h)
    (γ := fun c => gam fun _ => if c then (1, 0) else (0, 0)) (c0 := true)
    (n := 1) (ns := 1) (qh := 1) (m := 2) (mc := 2) (x0 := true)
    (a := fun _ => Adv.sign true Hdl.root fun _ => Adv.done (false, Hdl.root, (0, 0, 0)))
    (hpk0 := fun _ => by simp [pkU, Hdl.tw])
    (hm := fun _ _ _ => le_trans (card_le_univ _) (by simp))
    (hmc := fun _ => le_trans (card_le_univ _) (by simp))
    (hfit := fun _ _ => trivial) (hq := fun _ _ => trivial) (hs := fun _ _ => trivial)
    (e0 := fun _ => 0) (ht := fun _ => by simp)
    (w0 := 0) (hinj := ch_inj)

open Mdl in
open Classical in
set_option maxRecDepth 8000 in
/-- `hd_ckd_loop` at the instance, with μ = 1. -/
def hd_ckd_loop_model :=
  hd_ckd_loop (q := 5) (N := 2) (k := 1) (ℓ := 1) (Pt := 2) (Pw := 2) (midt := 1) (midw := 1)
    (τ := 1) (Msg := Bool) (MsgB := Bool × Option V) (Rho := Hdl Bool) (Ch := Bool) (Ω0 := Unit)
    (S := Bool) (ι := Unit) (P := 1)
    (g := Hdl.leaf) (ch := ch)
    (hch := fun c => ⟨fun _ => ch c, fun _ => ⟨0, by
      cases c <;> simp [ch]⟩, by simp⟩)
    (A := LinearMap.id) (B := 0) (bs := 0) (be := ∑ y, ‖tE y‖)
    (hPt := by norm_num) (hmidt := rfl) (hqt := by norm_num)
    (hPw := by norm_num) (hmidw := rfl) (hqw := by norm_num)
    (enc := Prod.mk) (henc := fun _ _ _ _ h => Prod.mk.inj h)
    (ρ0 := Hdl.root) (t := fun _ => s1) (sk := fun _ => s1) (sP := fun _ => 0)
    (eP := Hdl.tw tE)
    (step := Hdl.node) (lvl := Hdl.lvl) (D := 1) (hbs := le_rfl)
    (hbe := Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (hsP := fun _ _ => (add_zero _).symm) (heP := Hdl.hsP tE)
    (hs0 := rfl) (he0 := Hdl.hs0 tE) (hlvl := Hdl.hlvl)
    (hG := hG) (σ2 := 4095) (δ := hG) (NG := NG) (out := out 4095)
    (hh := hG_pos) (hNe := hNe) (hNG := hNG)
    (hσ := le_rfl) (hσ41 := by norm_num) (hδ0 := hG_pos) (hδ := le_rfl)
    (hlo := fun c _ _ _ _ h => round_lo hG_pos c _ h)
    (hhi := fun _ _ _ _ => round_hi hG_pos _)
    (γ' := gam) (c0 := fun _ => p1) (R := 1) (c0L := fun _ _ => b1)
    (hc0 := fun _ => acc1) (d := (0, 0)) (n := 1) (ns := 1) (qh := 1) (m := 2)
    (x0 := true) (hkP := by norm_num) (hk := by norm_num)
    (μ := 1) (hμ0 := zero_le_one)
    (aK := fun _ => AdvK.sign true [] fun _ => AdvK.done false [] (0, 0, 0))
    (hgood := fun y => ⟨by simp, Finset.single_le_sum (f := fun y => ‖tE y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ y)⟩)
    (hpk0 := fun _ => by simp [pkU, Hdl.tw])
    (hm := fun _ _ _ => le_trans (card_le_univ _) (by simp))
    (hμ := fun M _ => by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun g _ _ => Finset.prod_nonneg fun j _ => Qid_nonneg _ _)) ?_
      rw [sum_pi_prod]
      exact pow_le_one₀ (Finset.sum_nonneg fun c _ => Qid_nonneg _ _) (Qid_sum_le _ _))
    (hfit := fun _ _ => trivial) (hq := fun _ _ => trivial) (hs := fun _ _ => trivial)
    (e0 := fun _ => 0) (ht := fun _ => by simp)
    (w0 := 0) (hinj := ch_inj)

end

#print axioms hd_kdf_hard_model
#print axioms hd_ckd_any_model
#print axioms hd_final_model
#print axioms hd_ckd_loop_model
