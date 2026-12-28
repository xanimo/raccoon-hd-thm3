/-
Frontier and area of a preimage under the polar map, facts (3) and (5) of
`sampler-distance.md`.

`frontier_pre`: a frontier point of ymap⁻¹(S) other than 0 is the image under psi of a
frontier point of S, when 0 is not a frontier point of S. `psi_image`: psi maps a set S away
from 0 onto the points of the punctured disc that ymap sends into S. `area_pre`: the area of
that set is the integral over S of exp(−|y|²/(2w))/(2w), and `area_bounds` puts it between
the least and greatest value of that density times the area of S.
-/
import Polar

open MeasureTheory Set

noncomputable section

theorem frontier_preimage_at {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {S : Set β} {x : α} (hf : ContinuousAt f x) (hx : x ∈ frontier (f ⁻¹' S)) :
    f x ∈ frontier S := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    have hn : (closure S)ᶜ ∈ nhds (f x) := isClosed_closure.isOpen_compl.mem_nhds hc
    have hp := hf hn
    have := mem_closure_iff_nhds.mp hx.1 _ hp
    obtain ⟨z, hz1, hz2⟩ := this
    exact hz1 (subset_closure hz2)
  · intro hi
    have hn : interior S ∈ nhds (f x) := isOpen_interior.mem_nhds hi
    have hp := hf hn
    refine hx.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hp ?_))
    exact preimage_mono interior_subset

theorem nsq_pos_of_ne {x : ℝ × ℝ} (hx : x ≠ 0) : 0 < nsq x := by
  unfold nsq
  by_contra hc
  have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  exact hx (Prod.ext h1 h2)

theorem ymap_continuousAt (w : ℝ) {x : ℝ × ℝ} (hx : x ≠ 0) : ContinuousAt (ymap w) x := by
  have h0 : nsq x ≠ 0 := (nsq_pos_of_ne hx).ne'
  have hn : ContinuousAt nsq x := by
    unfold nsq
    fun_prop
  have hq : ContinuousAt (fun x => Real.sqrt (2 * w * (-Real.log (nsq x)) / nsq x)) x :=
    ((continuousAt_const.mul (hn.log h0).neg).div hn h0).sqrt
  exact (hq.mul continuousAt_fst).prodMk (hq.mul continuousAt_snd)

theorem ymap_outside (w : ℝ) (hw : 0 < w) {x : ℝ × ℝ} (h1 : 1 ≤ nsq x) : ymap w x = 0 := by
  have hl : 0 ≤ Real.log (nsq x) := Real.log_nonneg h1
  have hq : 2 * w * (-Real.log (nsq x)) / nsq x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  unfold ymap
  rw [Real.sqrt_eq_zero_of_nonpos hq]
  simp

/-- Fact (3). -/
theorem frontier_pre {w : ℝ} (hw : 0 < w) {S : Set (ℝ × ℝ)} (h0 : (0 : ℝ × ℝ) ∉ frontier S)
    {x : ℝ × ℝ} (hx : x ∈ frontier (ymap w ⁻¹' S)) : x = 0 ∨ x ∈ psi w '' frontier S := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  right
  have hf := frontier_preimage_at (ymap_continuousAt w hx0) hx
  have hp := nsq_pos_of_ne hx0
  by_cases h1 : nsq x < 1
  · exact ⟨ymap w x, hf, psi_ymap hw hp h1⟩
  · rw [ymap_outside w hw (not_lt.mp h1)] at hf
    exact (h0 hf).elim

theorem nsq_psi {w : ℝ} (hw : 0 < w) {y : ℝ × ℝ} (hy : 0 < nsq y) :
    nsq (psi w y) = Real.exp (-nsq y / (2 * w)) := by
  have e : nsq (psi w y) = phi w (nsq y) ^ 2 * nsq y := by
    simp only [psi, nsq]
    ring
  rw [e]
  unfold phi
  rw [div_pow, Real.sq_sqrt hy.le, div_mul_cancel₀ _ hy.ne', ← Real.exp_nat_mul]
  congr 1
  field_simp
  ring

theorem ymap_psi {w : ℝ} (hw : 0 < w) {y : ℝ × ℝ} (hy : 0 < nsq y) : ymap w (psi w y) = y := by
  have hn := nsq_psi hw hy
  set t := nsq y with ht
  have hs0 : 0 < Real.exp (-t / (2 * w)) := Real.exp_pos _
  have hq : 2 * w * (-Real.log (Real.exp (-t / (2 * w)))) / Real.exp (-t / (2 * w))
      = t / Real.exp (-t / (2 * w)) := by
    rw [Real.log_exp]
    congr 1
    field_simp
  have hphi : phi w t = Real.sqrt (Real.exp (-t / (2 * w))) / Real.sqrt t := by
    unfold phi
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hs1 : Real.sqrt (Real.exp (-t / (2 * w))) ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
  have hs2 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hone : Real.sqrt (t / Real.exp (-t / (2 * w))) * phi w t = 1 := by
    rw [hphi, Real.sqrt_div hy.le]
    field_simp
  unfold ymap
  rw [hn, hq]
  simp only [psi]
  refine Prod.ext ?_ ?_
  · show Real.sqrt (t / Real.exp (-t / (2 * w))) * (phi w t * y.1) = y.1
    rw [← mul_assoc, hone, one_mul]
  · show Real.sqrt (t / Real.exp (-t / (2 * w))) * (phi w t * y.2) = y.2
    rw [← mul_assoc, hone, one_mul]

/-- psi maps S onto the part of the punctured disc that ymap sends into S. -/
theorem psi_image {w : ℝ} (hw : 0 < w) {S : Set (ℝ × ℝ)} (hS : ∀ y ∈ S, 0 < nsq y) :
    psi w '' S = {x | 0 < nsq x ∧ nsq x < 1 ∧ ymap w x ∈ S} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hp := hS y hy
    refine ⟨?_, ?_, ?_⟩
    · rw [nsq_psi hw hp]
      exact Real.exp_pos _
    · rw [nsq_psi hw hp]
      have : 0 < 2 * w := by positivity
      exact (Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (by linarith) this)).trans_eq
        Real.exp_zero
    · rw [ymap_psi hw hp]
      exact hy
  · rintro ⟨h0, h1, hy⟩
    exact ⟨ymap w x, hy, psi_ymap hw h0 h1⟩

/-- The derivative of psi. -/
def dpsi (w : ℝ) (y : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![phi w (nsq y) + 2 * y.1 ^ 2 * -(phi w (nsq y) * (1 / (4 * w) + 1 / (2 * nsq y))),
       2 * y.1 * y.2 * -(phi w (nsq y) * (1 / (4 * w) + 1 / (2 * nsq y)));
       2 * y.1 * y.2 * -(phi w (nsq y) * (1 / (4 * w) + 1 / (2 * nsq y))),
       phi w (nsq y) + 2 * y.2 ^ 2 * -(phi w (nsq y) * (1 / (4 * w) + 1 / (2 * nsq y)))]
    ).toContinuousLinearMap

theorem psi_hasFDerivAt {w : ℝ} (hw : 0 < w) {y : ℝ × ℝ} (hy : 0 < nsq y) :
    HasFDerivAt (psi w) (dpsi w y) y := by
  have hn : HasFDerivAt nsq
      (y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) y := by
    have e : nsq = fun y : ℝ × ℝ => y.1 * y.1 + y.2 * y.2 := by
      funext y
      simp [nsq, sq]
    rw [e]
    exact (hasFDerivAt_fst.mul hasFDerivAt_fst).add (hasFDerivAt_snd.mul hasFDerivAt_snd)
  have hg := (phi_deriv hw hy).comp_hasFDerivAt y hn
  have h := HasFDerivAt.prodMk (𝕜 := ℝ) (hg.mul hasFDerivAt_fst) (hg.mul hasFDerivAt_snd)
  unfold dpsi
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · simp
    ring
  · simp
    ring

theorem dpsi_det {w : ℝ} (hw : 0 < w) {y : ℝ × ℝ} (hy : 0 < nsq y) :
    (dpsi w y).det = -(Real.exp (-nsq y / (2 * w)) / (2 * w)) := by
  have hn := nsq_psi hw hy
  have e : nsq (psi w y) = phi w (nsq y) ^ 2 * nsq y := by
    simp only [psi, nsq]
    ring
  rw [e] at hn
  unfold dpsi
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  rw [← hn]
  have hw' : w ≠ 0 := hw.ne'
  have hy' : nsq y ≠ 0 := hy.ne'
  have hy2 : y.1 ^ 2 + y.2 ^ 2 = nsq y := rfl
  field_simp
  ring_nf
  rw [show y.1 ^ 2 = nsq y - y.2 ^ 2 by rw [← hy2]; ring]
  ring

/-- Fact (5). -/
theorem area_pre {w : ℝ} (hw : 0 < w) {S : Set (ℝ × ℝ)} (hm : MeasurableSet S)
    (hS : ∀ y ∈ S, 0 < nsq y) :
    volume {x | 0 < nsq x ∧ nsq x < 1 ∧ ymap w x ∈ S}
      = ∫⁻ y in S, ENNReal.ofReal (Real.exp (-nsq y / (2 * w)) / (2 * w)) := by
  rw [← psi_image hw hS]
  have hinj : InjOn (psi w) S := by
    intro y hy y' hy' h
    have := congrArg (ymap w) h
    rwa [ymap_psi hw (hS y hy), ymap_psi hw (hS y' hy')] at this
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hm
    (fun y hy => (psi_hasFDerivAt hw (hS y hy)).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hm fun y hy => ?_
  rw [dpsi_det hw (hS y hy), abs_neg, abs_of_nonneg]
  have : 0 < 2 * w := by positivity
  exact div_nonneg (Real.exp_pos _).le this.le

/-- The area of the preimage between the least and greatest density on S. -/
theorem area_bounds {w : ℝ} (hw : 0 < w) {S : Set (ℝ × ℝ)} (hm : MeasurableSet S)
    (hfin : volume S ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hS : ∀ y ∈ S, a ^ 2 ≤ nsq y ∧ nsq y ≤ b ^ 2) :
    Real.exp (-b ^ 2 / (2 * w)) / (2 * w) * (volume S).toReal
        ≤ (volume {x | 0 < nsq x ∧ nsq x < 1 ∧ ymap w x ∈ S}).toReal ∧
      (volume {x | 0 < nsq x ∧ nsq x < 1 ∧ ymap w x ∈ S}).toReal
        ≤ Real.exp (-a ^ 2 / (2 * w)) / (2 * w) * (volume S).toReal := by
  have h2w : 0 < 2 * w := by positivity
  have hpos : ∀ y ∈ S, 0 < nsq y := fun y hy => lt_of_lt_of_le (by positivity) (hS y hy).1
  rw [area_pre hw hm hpos]
  have hL : 0 ≤ Real.exp (-b ^ 2 / (2 * w)) / (2 * w) := div_nonneg (Real.exp_pos _).le h2w.le
  have hU : 0 ≤ Real.exp (-a ^ 2 / (2 * w)) / (2 * w) := div_nonneg (Real.exp_pos _).le h2w.le
  have up : ∫⁻ y in S, ENNReal.ofReal (Real.exp (-nsq y / (2 * w)) / (2 * w))
      ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * w)) / (2 * w)) * volume S := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hm fun y hy => ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) h2w.le
    rw [div_le_div_iff_of_pos_right h2w]
    linarith [(hS y hy).1]
  have lo : ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * w)) / (2 * w)) * volume S
      ≤ ∫⁻ y in S, ENNReal.ofReal (Real.exp (-nsq y / (2 * w)) / (2 * w)) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hm fun y hy => ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) h2w.le
    rw [div_le_div_iff_of_pos_right h2w]
    linarith [(hS y hy).2]
  have hUfin : ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * w)) / (2 * w)) * volume S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  constructor
  · have := ENNReal.toReal_mono (ne_top_of_le_ne_top hUfin up) lo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at this
  · have := ENNReal.toReal_mono hUfin up
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hU] at this

end

#print axioms frontier_pre
#print axioms psi_image
#print axioms area_pre
#print axioms area_bounds
