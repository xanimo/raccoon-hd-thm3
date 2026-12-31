/-
The coefficient cap of `notes/hybrid.md`: every coefficient of a response rewritten to the base
key is under a cap Z with 4·Z < q.

A coefficient of c·v, for c a sum of τ terms ±x^d with distinct d < N, is a signed sum of τ
distinct coefficients of v, so it is at most √τ·‖v‖ and at most τ times a bound on every
coefficient of v. With the decomposition of `concrete_residual` that bounds z − c·s' and the
residual coefficient by coefficient, from the encoder's caps on z and on the hint.
-/
import Poly
import Tpow2

open Polynomial Finset

variable {q N' k : ℕ} [NeZero q]

/-- A coefficient of a sum is at most the sum over the terms. -/
theorem cabs_sum {ι κ : Type*} (s : Finset ι) (f : ι → MV q κ) (x : κ) :
    cabs ((∑ i ∈ s, f i) x) ≤ ∑ i ∈ s, cabs (f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cabs_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, MV.add_apply]
    exact (cabs_add _ _).trans (add_le_add le_rfl ih)

section wrap
open Fin.NatCast Fin.CommRing

/-- x^d moves the coefficient at x.2 − d to x.2, with a sign. -/
theorem cabs_monomial (d : Fin (N' + 1)) (v : MV q (Fin k × Fin (N' + 1)))
    (x : Fin k × Fin (N' + 1)) :
    cabs (((X ^ d.val : (ZMod q)[X]) • v) x) = cabs (v (x.1, x.2 - d)) := by
  rw [poly_smul, map_pow, aeval_X]
  rw [shift_pow_apply d.val (by omega), Fin.cast_val_eq_self]
  split_ifs
  · rw [neg_one_mul, cabs_neg]
  · rw [one_mul]

end wrap

variable {ι : Type*} (s : Finset ι) (u : ι → (ZMod q)[X]) (d : ι → Fin (N' + 1))

/-- A coefficient of c·v is at most the sum of τ coefficients of v. -/
theorem coeff_chal_sum (hu : ∀ i ∈ s, u i = X ^ (d i).val ∨ u i = -X ^ (d i).val)
    (v : MV q (Fin k × Fin (N' + 1))) (x : Fin k × Fin (N' + 1)) :
    cabs (((∑ i ∈ s, u i) • v) x) ≤ ∑ i ∈ s, cabs (v (x.1, x.2 - d i)) := by
  rw [sum_smul]
  refine (cabs_sum s _ x).trans (le_of_eq (sum_congr rfl fun i hi => ?_))
  obtain h | h := hu i hi
  · rw [h, cabs_monomial]
  · rw [h, neg_smul, MV.neg_apply, cabs_neg, cabs_monomial]

/-- So it is at most τ times a bound on every coefficient of v. -/
theorem coeff_chal_card (hu : ∀ i ∈ s, u i = X ^ (d i).val ∨ u i = -X ^ (d i).val)
    (v : MV q (Fin k × Fin (N' + 1))) (K : ℝ) (hK : ∀ y, cabs (v y) ≤ K)
    (x : Fin k × Fin (N' + 1)) : cabs (((∑ i ∈ s, u i) • v) x) ≤ s.card * K := by
  refine (coeff_chal_sum s u d hu v x).trans ?_
  calc ∑ i ∈ s, cabs (v (x.1, x.2 - d i)) ≤ ∑ _i ∈ s, K := sum_le_sum fun i _ => hK _
    _ = s.card * K := by simp

/-- And at most √τ·‖v‖ when the exponents are distinct. -/
theorem coeff_chal (hd : Set.InjOn d s)
    (hu : ∀ i ∈ s, u i = X ^ (d i).val ∨ u i = -X ^ (d i).val)
    (v : MV q (Fin k × Fin (N' + 1))) (x : Fin k × Fin (N' + 1)) :
    cabs (((∑ i ∈ s, u i) • v) x) ≤ Real.sqrt s.card * ‖v‖ := by
  classical
  have h1 := coeff_chal_sum s u d hu v x
  have h2 : (∑ i ∈ s, cabs (v (x.1, x.2 - d i))) ^ 2
      ≤ s.card * ∑ i ∈ s, cabs (v (x.1, x.2 - d i)) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hinj : ∀ i ∈ s, ∀ j ∈ s, (x.1, x.2 - d i) = (x.1, x.2 - d j) → i = j := by
    intro i hi j hj h
    exact hd hi hj (sub_right_injective (congrArg Prod.snd h))
  have h3 : ∑ i ∈ s, cabs (v (x.1, x.2 - d i)) ^ 2 ≤ ∑ y, cabs (v y) ^ 2 := by
    rw [← sum_image (f := fun y => cabs (v y) ^ 2) hinj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h0 : 0 ≤ ∑ i ∈ s, cabs (v (x.1, x.2 - d i)) := sum_nonneg fun _ _ => cabs_nonneg _
  have h4 : ∑ i ∈ s, cabs (v (x.1, x.2 - d i))
      ≤ Real.sqrt (s.card * ∑ y, cabs (v y) ^ 2) := by
    rw [← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at h4
  exact h1.trans h4

section cap
variable {ℓ Pt Pw midt midw : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]

/-- The rewritten response coefficient by coefficient: z − c·s' is within the cap on z plus
√τ·‖s'‖, and the residual within 2^νw times the cap on the hint, the two roundings and
√τ·‖e'‖. -/
theorem raccoon_cap (A : MV q (Fin ℓ × Fin (N' + 1)) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin (N' + 1)))
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (t tρ e' : MV q (Fin k × Fin (N' + 1))) (s' : MV q (Fin ℓ × Fin (N' + 1)))
    (σ : (ZMod q)[X] × MV q (Fin ℓ × Fin (N' + 1)) × MV (q / Pw) (Fin k × Fin (N' + 1)))
    (hd : Set.InjOn d s) (hu : ∀ i ∈ s, u i = X ^ (d i).val ∨ u i = -X ^ (d i).val)
    (hc : σ.1 = ∑ i ∈ s, u i) (htρ : tρ = t + A s' + e')
    (Zc Hc : ℝ) (hz : ∀ x, cabs (σ.2.1 x) ≤ Zc) (hh : ∀ x, cabs (σ.2.2 x) ≤ Hc) :
    (∀ x, cabs ((σ.2.1 - σ.1 • s') x) ≤ Zc + Real.sqrt s.card * ‖s'‖) ∧
    ∀ x, cabs ((upV q Pw (commit A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) tρ σ)
        - (A (σ.2.1 - σ.1 • s') - σ.1 • t)) x)
      ≤ Pw * Hc + midw + 2 * (q % Pw : ℕ) + Real.sqrt s.card * ‖e'‖
        + s.card * (midt + (q % Pt : ℕ)) := by
  obtain ⟨c, z, h⟩ := σ
  simp only at hc hz hh ⊢
  subst hc
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [MV.sub_apply, sub_eq_add_neg]
    refine (cabs_add _ _).trans ?_
    rw [cabs_neg]
    exact add_le_add (hz x) (coeff_chal s u d hd hu s' x)
  · set c : (ZMod q)[X] := ∑ i ∈ s, u i with hcdef
    have hex : ∃ δρ : MV q (Fin k × Fin (N' + 1)),
        (∀ i, (Pt : ZMod q) * ((rnd1 q Pt midt (tρ i)).val : ZMod q) = tρ i - δρ i)
        ∧ ∀ i, cabs (δρ i) ≤ midt + (q % Pt : ℕ) := by
      choose δ0 h0 h0b using fun i => rnd1_back_tight q Pt midt hPt hmidt hqt (tρ i)
      exact ⟨δ0, h0, h0b⟩
    obtain ⟨δρ, hδ, hδb⟩ := hex
    have hth : (C (Pt : ZMod q) : (ZMod q)[X]) • rtV q Pt midt tρ = tρ - δρ := by
      rw [C_smul']; funext i; exact hδ i
    set Y : MV q (Fin k × Fin (N' + 1)) := A z - (C (Pt : ZMod q) * c) • rtV q Pt midt tρ with hY
    have hex2 : ∃ g : MV q (Fin k × Fin (N' + 1)),
        (∀ i, (Pw : ZMod q) * ((rnd1 q Pw midw (Y i) + h i).val : ZMod q) = Y i + g i)
        ∧ ∀ i, cabs (g i) ≤ Pw * cabs (h i) + midw + 2 * (q % Pw : ℕ) := by
      choose g0 h0 h0b using fun i => up_rnd1 q Pw midw hPw hmidw hqw (Y i) (h i)
      exact ⟨g0, h0, h0b⟩
    obtain ⟨g, hg, hgb⟩ := hex2
    have hup : upV q Pw (commit A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) tρ (c, z, h))
        = Y + g := by
      funext i; exact hg i
    have hYe : Y = A z - c • t - c • A s' - c • e' + c • δρ := by
      rw [hY, mul_comm _ c, mul_smul, hth, htρ]
      simp only [smul_sub, smul_add]; abel
    have hres : upV q Pw (commit A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) tρ (c, z, h))
        - (A (z - c • s') - c • t) = g + -(c • e') + c • δρ := by
      rw [hup, hYe, map_sub, map_smul]; abel
    rw [hres, MV.add_apply, MV.add_apply, MV.neg_apply]
    refine (cabs_add _ _).trans ?_
    have h1 := cabs_add (g x) (-((c • e') x))
    rw [cabs_neg] at h1
    have h2 := coeff_chal s u d hd hu e' x
    have h3 := coeff_chal_card s u d hu δρ _ hδb x
    have h4 := hgb x
    have h5 : (Pw : ℝ) * cabs (h x) ≤ Pw * Hc :=
      mul_le_mul_of_nonneg_left (hh x) (Nat.cast_nonneg _)
    linarith

end cap

namespace Tpow2

/-- The numbers of the set: caps 2^24 − 1 on z and 2^6 − 1 on the hint, weight 39, tweaks
summed over 31 steps within √7553500 and √8934139 each. Both parts are under 35200000. -/
theorem cap_num (ns ne : ℝ) (hns0 : 0 ≤ ns) (hne0 : 0 ≤ ne)
    (hns : ns ≤ (31 : ℕ) * Real.sqrt 7553500) (hne : ne ≤ (31 : ℕ) * Real.sqrt 8934139) :
    ((2 : ℝ) ^ 24 - 1) + Real.sqrt (39 : ℕ) * ns ≤ 35200000 ∧
    (Pw : ℝ) * (2 ^ 6 - 1) + midw + 2 * (Tpow2.q % Pw : ℕ) + Real.sqrt (39 : ℕ) * ne
      + (39 : ℕ) * (midt + (Tpow2.q % Pt : ℕ)) ≤ 35200000 := by
  have h1 : Real.sqrt 7553500 ≤ 2748.37 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2 : Real.sqrt 8934139 ≤ 2989.01 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : Real.sqrt (39 : ℕ) ≤ 6.245 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h30 : 0 ≤ Real.sqrt (39 : ℕ) := Real.sqrt_nonneg _
  have hs : Real.sqrt (39 : ℕ) * ns ≤ 6.245 * (31 * 2748.37) := by
    refine mul_le_mul h3 (hns.trans ?_) hns0 (by norm_num)
    push_cast; linarith
  have he : Real.sqrt (39 : ℕ) * ne ≤ 6.245 * (31 * 2989.01) := by
    refine mul_le_mul h3 (hne.trans ?_) hne0 (by norm_num)
    push_cast; linarith
  have hm : (Tpow2.q % Pw : ℕ) = 1 := q_mod_Pw
  have hm' : (Tpow2.q % Pt : ℕ) = 1 := q_mod_Pt
  refine ⟨by norm_num at hs ⊢; linarith, ?_⟩
  rw [hm, hm']
  simp only [Pw, midw, midt]
  norm_num at he ⊢
  linarith

/-- The cap is under q/4. -/
theorem cap_quarter : 4 * 35200000 < Tpow2.q := by decide

/-- Both at once for the set: every coefficient of the rewritten response is under 35200000. -/
theorem cap {ι : Type*}
    (s : Finset ι) (u : ι → (ZMod Tpow2.q)[X]) (d : ι → Fin (255 + 1))
    (A : MV Tpow2.q (Fin 4 × Fin (255 + 1)) →ₗ[(ZMod Tpow2.q)[X]]
      MV Tpow2.q (Fin 5 × Fin (255 + 1)))
    (t tρ e' : MV Tpow2.q (Fin 5 × Fin (255 + 1))) (s' : MV Tpow2.q (Fin 4 × Fin (255 + 1)))
    (σ : (ZMod Tpow2.q)[X] × MV Tpow2.q (Fin 4 × Fin (255 + 1))
      × MV (Tpow2.q / Pw) (Fin 5 × Fin (255 + 1)))
    (hd : Set.InjOn d s) (hu : ∀ i ∈ s, u i = X ^ (d i).val ∨ u i = -X ^ (d i).val)
    (hc : σ.1 = ∑ i ∈ s, u i) (hτ : s.card = 39) (htρ : tρ = t + A s' + e')
    (hs : ‖s'‖ ≤ (31 : ℕ) * Real.sqrt 7553500) (he : ‖e'‖ ≤ (31 : ℕ) * Real.sqrt 8934139)
    (hz : ∀ x, cabs (σ.2.1 x) ≤ 2 ^ 24 - 1) (hh : ∀ x, cabs (σ.2.2 x) ≤ 2 ^ 6 - 1) :
    (∀ x, cabs ((σ.2.1 - σ.1 • s') x) ≤ 35200000) ∧
    ∀ x, cabs ((upV Tpow2.q Pw (commit A (C (Pt : ZMod Tpow2.q)) (rtV Tpow2.q Pt midt)
        (rndV Tpow2.q Pw midw) tρ σ) - (A (σ.2.1 - σ.1 • s') - σ.1 • t)) x) ≤ 35200000 := by
  obtain ⟨h1, h2⟩ := raccoon_cap s u d A hPt hmidt hqt hPw hmidw hqw t tρ e' s' σ hd hu hc htρ
    _ _ hz hh
  obtain ⟨n1, n2⟩ := cap_num ‖s'‖ ‖e'‖ (norm_nonneg _) (norm_nonneg _) hs he
  rw [hτ] at h1 h2
  exact ⟨fun x => (h1 x).trans n1, fun x => (h2 x).trans n2⟩

/-- A signature that verifies under a derived key, rewritten to the base key, is in the valid
set of `notes/hybrid.md`: its norm is within half the MSIS bound and every coefficient is
under the cap. -/
theorem in_S {Msg ι : Type*} (s : Finset ι) (u : ι → (ZMod Tpow2.q)[X]) (d : ι → Fin (255 + 1))
    (H HA : MV Tpow2.q (Fin 5 × Fin (255 + 1)) × Msg × MV (Tpow2.q / Pw) (Fin 5 × Fin (255 + 1))
      → (ZMod Tpow2.q)[X])
    (A : MV Tpow2.q (Fin 4 × Fin (255 + 1)) →ₗ[(ZMod Tpow2.q)[X]]
      MV Tpow2.q (Fin 5 × Fin (255 + 1)))
    (t tρ e' : MV Tpow2.q (Fin 5 × Fin (255 + 1))) (s' : MV Tpow2.q (Fin 4 × Fin (255 + 1)))
    (μ μρ : Msg) (σ : (ZMod Tpow2.q)[X] × MV Tpow2.q (Fin 4 × Fin (255 + 1))
      × MV (Tpow2.q / Pw) (Fin 5 × Fin (255 + 1)))
    (hd : Set.InjOn d s) (hu : ∀ i ∈ s, u i = X ^ (d i).val ∨ u i = -X ^ (d i).val)
    (hc : σ.1 = ∑ i ∈ s, u i) (hτ : s.card = 39) (htρ : tρ = t + A s' + e')
    (hs : ‖s'‖ ≤ (31 : ℕ) * Real.sqrt 7553500) (he : ‖e'‖ ≤ (31 : ℕ) * Real.sqrt 8934139)
    (hz : ∀ x, cabs (σ.2.1 x) ≤ 2 ^ 24 - 1) (hh : ∀ x, cabs (σ.2.2 x) ≤ 2 ^ 6 - 1)
    (hHA : ∀ w, HA (tρ, μ, w) = H (t, μρ, w))
    (hv : verify HA A (C (Pt : ZMod Tpow2.q)) (rtV Tpow2.q Pt midt) (rndV Tpow2.q Pw midw)
      (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) 90364277 tρ μ σ) :
    pairSemi (q' := Tpow2.q) (1 : ℝ) zero_le_one (σ.2.1 - σ.1 • s',
        upV Tpow2.q Pw (commit A (C (Pt : ZMod Tpow2.q)) (rtV Tpow2.q Pt midt)
          (rndV Tpow2.q Pw midw) tρ σ) - (A (σ.2.1 - σ.1 • s') - σ.1 • t))
      ≤ 305083453.56 / 2 ∧
    (∀ x, cabs ((σ.2.1 - σ.1 • s') x) ≤ 35200000) ∧
    ∀ x, cabs ((upV Tpow2.q Pw (commit A (C (Pt : ZMod Tpow2.q)) (rtV Tpow2.q Pt midt)
        (rndV Tpow2.q Pw midw) tρ σ) - (A (σ.2.1 - σ.1 • s') - σ.1 • t)) x) ≤ 35200000 := by
  refine ⟨?_, cap s u d A t tρ e' s' σ hd hu hc hτ htρ hs he hz hh⟩
  have hr := (raccoon_residual H HA A 90364277 hPt hmidt hqt hPw hmidw hqw t tρ e' s' μ μρ σ s u
    (fun i hi => ⟨(d i).val, hu i hi⟩) hc htρ hHA hv).2
  refine hr.trans ?_
  rw [hτ]
  have hb := msis_bound
  have h1 : ((39 : ℕ) : ℝ) * ‖s'‖ ≤ (39 : ℕ) * ((31 : ℕ) * Real.sqrt 7553500) :=
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  have h2 : ((39 : ℕ) : ℝ) * ‖e'‖ ≤ (39 : ℕ) * ((31 : ℕ) * Real.sqrt 8934139) :=
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  have e : ((255 + 1 : ℕ) : ℝ) = ((256 : ℕ) : ℝ) := rfl
  rw [e]
  push_cast at hb h1 h2 ⊢
  linarith

end Tpow2

#print axioms raccoon_cap
#print axioms Tpow2.in_S
