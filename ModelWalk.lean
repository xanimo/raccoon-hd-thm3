/-
An instance of every hypothesis of `hd_kdf_walk` at once.

`Model.lean` applies `hd_all_retry`, whose proof goes down through `hd_all_seed`, `hd_all_mu`,
`hd_all`, `hd_kdf` and `hd_final2`. `hd_kdf_walk` is beside that chain and not on it, so the
instance there says nothing of it. This is the same small instance for `hd_kdf_walk`: two
messages, two seeds, two challenges, two coins and the handles of `HandleModel.lean` over
Z_5[x]/(x^2+1), with the counts m, mc and mk the trivial ones.
-/
import Model
import KdfWalk

open Finset Polynomial

set_option linter.defProp false

noncomputable section

open Mdl in
set_option maxRecDepth 8000 in
/-- `hd_kdf_walk` at the instance. -/
def hd_kdf_walk_model :=
  hd_kdf_walk (q := 5) (N := 2) (k := 1) (ℓ := 1) (Pt := 2) (Pw := 2) (midt := 1) (midw := 1)
    (τ := 1) (Msg := Bool) (MsgB := Bool × Option V) (Rho := Hdl Bool) (Ch := Bool) (Ω0 := Unit)
    (S := Bool) (Coin := Bool) (Kx := Unit) (ι := Unit)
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
    (n := 1) (ns := 1) (qh := 1) (m := 2) (mc := 2) (mk := 2) (x0 := true)
    (aC := fun _ => AdvC.sign true Hdl.root fun _ => AdvC.done false Hdl.root (0, 0, 0))
    (hgood := fun y => ⟨by simp, Finset.single_le_sum (f := fun y => ‖tE y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ y)⟩)
    (hpk0 := fun _ => by simp [pkU, Hdl.tw])
    (hm := fun _ _ _ => le_trans (card_le_univ _) (by simp))
    (hmk := fun _ _ _ => le_trans (card_le_univ _) (by simp))
    (hmc := fun _ => le_trans (card_le_univ _) (by simp))
    (hfit := fun _ _ => trivial) (hq := fun _ _ => trivial) (hs := fun _ _ => trivial)
    (e0 := fun _ => 0) (ht := fun _ => by simp)
    (w0 := 0) (hinj := ch_inj)

end

#print axioms hd_kdf_walk_model
