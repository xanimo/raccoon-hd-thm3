/-
`hd_all_retry` at the numbers of the tpow2 set.

`Model.lean` shows the hypotheses hold together at q = 5, N = 2 with one mask pair and one
tweak pair. This is the same check at q = 531628033, N = 256, k = 5, ℓ = 4, 16 and 19 bits
dropped, τ = 39, the widths 2^41 − 1/12 and 2^12 − 1/12, the grid step 2^-127 and the band
2^-128 + 2^-148, 512 + 640 mask pairs and 512 + 640 tweak pairs laid out two coefficients a
pair, 31 steps, 2^20 signatures and the set's B, B_s and B_e.

What stands in for the scheme's own objects: the matrix and the secret are zero, there are
two challenges (the sum of X^i for i < 39 and its negative), two messages and two derivation
seeds, the sampler is rounding to the nearest integer, a seed's tweak comes from grid points
whose output is 0, the hardened hash has one point and one secret, the sampler's loop is cut
at one attempt and the retry has one further attempt, the adversary stops at once and every
signature is accepted. So this says that the arithmetic and the shapes of the set meet the
hypotheses together, and nothing about the matrix, the challenge map, ctgauss or the hashes.
-/
import Model
import Tpow2

open Finset Polynomial

set_option linter.defProp false
set_option maxRecDepth 8000

noncomputable section

namespace MdlT

open Mdl (hG NG hG_pos hNe hNG hG4 hN4 p1 b1 acc1 out)

abbrev VL := MV Tpow2.q (Fin 4 × Fin 256)
abbrev VK := MV Tpow2.q (Fin 5 × Fin 256)

instance : Fintype VL := inferInstanceAs (Fintype (Fin 4 × Fin 256 → ZMod Tpow2.q))
instance : Fintype VK := inferInstanceAs (Fintype (Fin 5 × Fin 256 → ZMod Tpow2.q))
instance : Fintype (MV (Tpow2.q / Tpow2.Pw) (Fin 5 × Fin 256)) :=
  inferInstanceAs (Fintype (Fin 5 × Fin 256 → ZMod (Tpow2.q / Tpow2.Pw)))

/-- The grid step of `Model.lean` is the set's. -/
theorem hGv : hG = (1 / 2 : ℝ) ^ 127 := by
  have h := hNG
  rw [hNe] at h
  rw [eq_inv_of_mul_eq_one_right h]
  norm_num

theorem hδ : Tpow2.δ ≤ hG := by
  rw [hGv]
  exact Tpow2.hδ

/-- The grid point next to (1, 0). -/
theorem pt0 : pt hG ((NG : ℤ) - 1, 0) = (1 - hG, 0) := by
  have h := hNG
  simp only [pt]
  refine Prod.ext ?_ ?_
  · show (((NG : ℤ) - 1 : ℤ) : ℝ) * hG = 1 - hG
    push_cast
    linarith
  · show ((0 : ℤ) : ℝ) * hG = 0
    simp

theorem mem0 : (((NG : ℤ) - 1, 0) : ℤ × ℤ) ∈ discPts hG NG := by
  have hN := hN4
  have hp := hG_pos
  have h4 := hG4
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · show (((NG : ℤ) - 1, 0) : ℤ × ℤ)
      ∈ Finset.Ico (-(NG : ℤ)) NG ×ˢ Finset.Ico (-(NG : ℤ)) NG
    simp only [Finset.mem_product, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [pt0]
    simp only [nsq]
    nlinarith
  · rw [pt0]
    simp only [nsq]
    nlinarith

/-- A draw whose output is 0 at every width up to 2^41. -/
def p0 : Pts hG NG := ⟨((NG : ℤ) - 1, 0), mem0⟩

theorem out0 {w : ℝ} (hw : w ≤ 2 ^ 41) : out w p0.1 = (0, 0) := by
  have hp := hG_pos
  have h4 := hG4
  have hu : (3 / 4 : ℝ) ≤ 1 - hG := by linarith
  have hu0 : (0 : ℝ) < 1 - hG := by linarith
  have hu1 : 1 - hG < 1 := by linarith
  have hns : nsq ((1 - hG, 0) : ℝ × ℝ) = (1 - hG) ^ 2 := by simp [nsq]
  -- the log is small
  have hL0 : 0 ≤ -Real.log ((1 - hG) ^ 2) := by
    have : Real.log ((1 - hG) ^ 2) ≤ 0 :=
      Real.log_nonpos (sq_nonneg _) (by nlinarith)
    linarith
  have hL : -Real.log ((1 - hG) ^ 2) ≤ (8 / 3) * hG := by
    rw [Real.log_pow]
    push_cast
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
    rw [Real.log_inv] at h1
    have h2 : (1 - hG)⁻¹ - 1 ≤ (4 / 3) * hG := by
      rw [inv_eq_one_div, div_sub_one hu0.ne', div_le_iff₀ hu0]
      nlinarith
    linarith
  have hsmall : hG ≤ (1 / 2 : ℝ) ^ 127 := le_of_eq hGv
  have hf : Real.sqrt (2 * w * (-Real.log ((1 - hG) ^ 2)) / (1 - hG) ^ 2) ≤ 1 / 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have ha : 2 * w * (-Real.log ((1 - hG) ^ 2)) ≤ 2 * 2 ^ 41 * ((8 / 3) * hG) :=
      mul_le_mul (by linarith) hL hL0 (by positivity)
    have hb : (2 : ℝ) * 2 ^ 41 * ((8 / 3) * hG) ≤ 2 * 2 ^ 41 * ((8 / 3) * (1 / 2) ^ 127) := by
      have : (0 : ℝ) ≤ 2 * 2 ^ 41 := by positivity
      nlinarith
    have hc : (2 : ℝ) * 2 ^ 41 * ((8 / 3) * (1 / 2) ^ 127) ≤ (1 / 4) ^ 2 * (3 / 4) ^ 2 := by
      norm_num
    have hd : ((1 / 4 : ℝ)) ^ 2 * (3 / 4) ^ 2 ≤ (1 / 4) ^ 2 * (1 - hG) ^ 2 := by
      have : ((3 / 4 : ℝ)) ^ 2 ≤ (1 - hG) ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
      nlinarith
    linarith
  have hf0 : 0 ≤ Real.sqrt (2 * w * (-Real.log ((1 - hG) ^ 2)) / (1 - hG) ^ 2) :=
    Real.sqrt_nonneg _
  show (round (ymap w (pt hG ((NG : ℤ) - 1, 0))).1, round (ymap w (pt hG ((NG : ℤ) - 1, 0))).2)
    = (0, 0)
  rw [pt0]
  simp only [ymap, hns]
  refine Prod.ext ?_ ?_
  · show round (Real.sqrt (2 * w * (-Real.log ((1 - hG) ^ 2)) / (1 - hG) ^ 2) * (1 - hG)) = 0
    rw [round_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · have := mul_nonneg hf0 hu0.le
      linarith
    · nlinarith
  · show round (Real.sqrt (2 * w * (-Real.log ((1 - hG) ^ 2)) / (1 - hG) ^ 2) * 0) = 0
    simp

/-- A vector from pairs, two coefficients a pair: the pair m of a polynomial gives its
coefficients 2m and 2m + 1, as `gauss_w` and `gauss_t` of `sign.cpp` fill them. -/
def lay {r : ℕ} (b : Fin r × Fin 128 → ℤ × ℤ) : MV Tpow2.q (Fin r × Fin 256) := fun i =>
  if (i.2 : ℕ) % 2 = 0 then
    ((b (i.1, ⟨(i.2 : ℕ) / 2, by have := i.2.isLt; omega⟩)).1 : ZMod Tpow2.q)
  else ((b (i.1, ⟨(i.2 : ℕ) / 2, by have := i.2.isLt; omega⟩)).2 : ZMod Tpow2.q)

def i1 {r : ℕ} (j : Fin r × Fin 128) : Fin r × Fin 256 :=
  (j.1, ⟨2 * (j.2 : ℕ), by have := j.2.isLt; omega⟩)

def i2 {r : ℕ} (j : Fin r × Fin 128) : Fin r × Fin 256 :=
  (j.1, ⟨2 * (j.2 : ℕ) + 1, by have := j.2.isLt; omega⟩)

theorem lay1 {r : ℕ} (b : Fin r × Fin 128 → ℤ × ℤ) (j : Fin r × Fin 128) :
    lay b (i1 j) = ((b j).1 : ZMod Tpow2.q) := by
  obtain ⟨a, m⟩ := j
  have h0 : (2 * (m : ℕ)) % 2 = 0 := by omega
  have h1 : (⟨2 * (m : ℕ) / 2, by have := m.isLt; omega⟩ : Fin 128) = m := Fin.ext (by simp)
  simp only [lay, i1, h0, ite_true, h1]

theorem lay2 {r : ℕ} (b : Fin r × Fin 128 → ℤ × ℤ) (j : Fin r × Fin 128) :
    lay b (i2 j) = ((b j).2 : ZMod Tpow2.q) := by
  obtain ⟨a, m⟩ := j
  have h0 : ¬ (2 * (m : ℕ) + 1) % 2 = 0 := by omega
  have h1 : (⟨(2 * (m : ℕ) + 1) / 2, by have := m.isLt; omega⟩ : Fin 128) = m :=
    Fin.ext (by simp; omega)
  simp only [lay, i2, h0, ite_false, h1]

theorem lay_zero {r : ℕ} : lay (r := r) (fun _ => (0, 0)) = 0 := by
  funext i
  simp [lay]

/-- The two challenges over any ring: the sum of X^i for i < 39 and its negative. -/
def chR (R : Type) [CommRing R] (c : Bool) : R[X] :=
  ∑ i : Fin 39, (if c then X ^ (i : ℕ) else -X ^ (i : ℕ))

theorem chR_hch (R : Type) [CommRing R] (c : Bool) : ∃ u : Fin 39 → R[X],
    (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ chR R c = ∑ i, u i :=
  ⟨fun i => if c then X ^ (i : ℕ) else -X ^ (i : ℕ),
    fun i => ⟨i, by cases c <;> simp⟩, rfl⟩

theorem chR_true (R : Type) [CommRing R] : (chR R true).eval 1 = ((39 : ℕ) : R) := by
  simp only [chR, ite_true, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem chR_false (R : Type) [CommRing R] : (chR R false).eval 1 = -((39 : ℕ) : R) := by
  simp only [chR, Bool.false_eq_true, ite_false, Polynomial.eval_finsetSum, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one]

/-- They differ where 78 is not 0: at 1 one is 39 and the other −39. -/
theorem chR_inj (R : Type) [CommRing R] (h78 : ((78 : ℕ) : R) ≠ 0) :
    Function.Injective (chR R) := by
  have key : chR R true ≠ chR R false := by
    intro h
    have h2 := congrArg (Polynomial.eval 1) h
    rw [chR_true, chR_false] at h2
    apply h78
    have e : ((78 : ℕ) : R) = ((39 : ℕ) : R) + ((39 : ℕ) : R) := by
      rw [← Nat.cast_add]
    rw [e]
    nth_rewrite 1 [h2]
    exact neg_add_cancel _
  intro a b hab
  cases a
  · cases b
    · rfl
    · exact absurd hab.symm key
  · cases b
    · exact absurd hab key
    · rfl

theorem q_not_dvd : ¬ Tpow2.q ∣ 78 := by
  intro h
  have h1 : Tpow2.q ≤ 78 := Nat.le_of_dvd (by norm_num) h
  have h2 : (78 : ℕ) < Tpow2.q := by decide
  omega

theorem h78 : ((78 : ℕ) : ZMod Tpow2.q) ≠ 0 := fun h =>
  q_not_dvd ((ZMod.natCast_eq_zero_iff 78 Tpow2.q).mp h)

/-- A seed's tweak: the sampler's output at the seed's draws, laid out in pairs. Every draw of
either seed is `p0`. -/
def emb (_ : Bool) (_ : (Fin 4 × Fin 128) ⊕ (Fin 5 × Fin 128)) : Pts hG NG := p0

def tS (y : Bool) : VL := lay fun i => out Tpow2.wKey (emb y (Sum.inl i)).1
def tE (y : Bool) : VK := lay fun j => out Tpow2.wKey (emb y (Sum.inr j)).1

theorem tS_zero (y : Bool) : tS y = 0 := by
  unfold tS emb
  simp only [out0 Tpow2.hσt41]
  exact lay_zero

theorem tE_zero (y : Bool) : tE y = 0 := by
  unfold tE emb
  simp only [out0 Tpow2.hσt41]
  exact lay_zero

/-- The account's key: with the zero matrix it is the error part. -/
def kv : VK := fun _ => 1

end MdlT

open MdlT in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- `hd_all_retry` at the set's numbers. -/
def hd_all_retry_tpow2 :=
  hd_all_retry (q := Tpow2.q) (N := 256) (k := 5) (ℓ := 4) (Pt := Tpow2.Pt) (Pw := Tpow2.Pw)
    (midt := Tpow2.midt) (midw := Tpow2.midw) (τ := 39)
    (Msg := Bool) (MsgB := Bool × Option VK) (Rho := Hdl Bool) (Ch := Bool) (S := Bool)
    (Kx := Unit) (ι := Unit) (Qh := Unit) (Ch' := Unit) (K := Unit) (ιh := Unit) (P := 1152)
    (g := Hdl.leaf) (ch := chR (ZMod Tpow2.q)) (hch := chR_hch (ZMod Tpow2.q))
    (A := 0) (B := 90364277) (bs := Real.sqrt 7553500) (be := Real.sqrt 8934139)
    (hPt := Tpow2.hPt) (hmidt := Tpow2.hmidt) (hqt := Tpow2.hqt)
    (hPw := Tpow2.hPw) (hmidw := Tpow2.hmidw) (hqw := Tpow2.hqw)
    (enc := Prod.mk) (henc := fun _ _ _ _ h => Prod.mk.inj h)
    (ρ0 := Hdl.root) (t := fun _ => kv) (sk := fun _ => 0) (sP := Hdl.tw tS)
    (eP := Hdl.tw tE)
    (step := Hdl.node) (lvl := Hdl.lvl) (D := 31) (un := Hdl.un) (hun := Hdl.hun)
    (hD := Hdl.hD (by norm_num)) (nk := fun _ _ => ()) (hbs := Real.sqrt_nonneg _)
    (hbe := Real.sqrt_nonneg _)
    (hsP := Hdl.hsP tS) (heP := Hdl.hsP tE)
    (hs0 := Hdl.hs0 tS) (he0 := Hdl.hs0 tE) (hlvl := Hdl.hlvl)
    (hG := Mdl.hG) (σ2 := Tpow2.wMask) (δ := Tpow2.δ) (NG := Mdl.NG) (out := Mdl.out Tpow2.wMask)
    (hh := Mdl.hG_pos) (hNe := Mdl.hNe) (hNG := Mdl.hNG)
    (hσ := Tpow2.hσ) (hσ41 := Tpow2.hσ41) (hδ0 := Tpow2.hδ0) (hδ := hδ)
    (hlo := fun c _ _ _ _ h => round_lo Tpow2.hδ0 c _ h)
    (hhi := fun _ _ _ _ => round_hi Tpow2.hδ0 _)
    (γ' := fun g => (lay fun i => g ((Fintype.equivFinOfCardEq (by simp) :
        (Fin 4 × Fin 128) ⊕ (Fin 5 × Fin 128) ≃ Fin 1152) (Sum.inl i)),
      lay fun j => g ((Fintype.equivFinOfCardEq (by simp) :
        (Fin 4 × Fin 128) ⊕ (Fin 5 × Fin 128) ≃ Fin 1152) (Sum.inr j))))
    (c0 := fun _ => Mdl.p1) (R := 1) (c0L := fun _ _ => Mdl.b1)
    (hc0 := fun _ => Mdl.acc1) (d := (0, 0)) (n := 2 ^ 20) (ns := 2 ^ 20) (qh := 2 ^ 64) (mk := 2)
    (x0 := true) (hkP := by norm_num) (hk := by norm_num)
    (aH := fun _ => AdvH.done false Hdl.root (0, 0, 0))
    (hgood := fun y => ⟨by rw [Hdl.tw_leaf, tS_zero, norm_zero]; exact Real.sqrt_nonneg _,
      by rw [Hdl.tw_leaf, tE_zero, norm_zero]; exact Real.sqrt_nonneg _⟩)
    (hpk0 := fun _ => by simp [pkU, Hdl.tw])
    (hfit := fun _ _ => trivial) (hq := fun _ _ => trivial) (hs := fun _ _ => trivial)
    (qH := 2 ^ 64) (hqH := fun _ => trivial)
    (xs := fun _ _ => ()) (hx := fun _ _ _ _ => Subsingleton.elim _ _)
    (hpt := fun _ _ _ _ _ => Subsingleton.elim _ _)
    (e0 := fun _ => kv) (ht := fun _ => by simp)
    (w0 := 0) (hinj := chR_inj (ZMod Tpow2.q) h78)
    (Ja := Fin 4 × Fin 128) (Jb := Fin 5 × Fin 128)
    (e := Fintype.equivFinOfCardEq (by simp))
    (Rm := lay) (Em := lay) (i1 := i1) (i2 := i2)
    (hE1 := lay1) (hE2 := lay2)
    (hγ := fun _ => rfl)
    (H := Tpow2.H) (hH := Tpow2.hH)
    (σt2 := Tpow2.wKey) (outT := Mdl.out Tpow2.wKey) (hσt := Tpow2.hσt) (hσt41 := Tpow2.hσt41)
    (hloT := fun c _ _ _ _ h => round_lo Tpow2.hδ0 c _ h)
    (hhiT := fun _ _ _ _ => round_hi Tpow2.hδ0 _)
    (Ta := Fin 4 × Fin 128) (Tb := Fin 5 × Fin 128) (Cc := Unit)
    (emb := emb)
    (cS := 2) (hemb := fun _ => le_trans (card_le_univ _) (by simp))
    (Rt := lay) (Et := lay) (j1 := i1) (j2 := i2)
    (hEt1 := lay1) (hEt2 := lay2)
    (hgs := fun _ => rfl) (hge := fun _ => rfl)
    (cc := fun _ => ()) (fk := fun _ => ()) (hfk := fun _ _ _ => rfl)
    (hcc := fun _ => le_trans (card_le_univ _) (by simp))
    (E := Unit) (Rr := 1) (acc := fun _ _ _ _ _ => True) (ex := fun _ _ _ _ => (0, 0))
    (pc := 0) (hp := fun _ _ _ _ => by simp)

end

#print axioms hd_all_retry_tpow2

#print axioms MdlT.out0
#print axioms MdlT.chR_inj
#print axioms MdlT.lay1
#print axioms MdlT.lay2
