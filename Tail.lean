import Mathlib

/-!
The tail of a sum of squares of independent sub-gaussian coordinates:
`Pr[c² V d ≤ Σ Xᵢ²] ≤ (c² e^(1 - c²))^(d/2)` for `c > 1`, which is the step `tail.py` uses
between the proxy of one coordinate and the bound on a tweak.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Tail

lemma pdf_mul (a x : ℝ) :
    gaussianPDFReal 0 1 x * rexp (a * x ^ 2) = (√(2 * π))⁻¹ * rexp (-(1 / 2 - a) * x ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma integrable_exp_sq {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun g : ℝ => rexp (a * g ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have h : (fun x => rexp (a * x ^ 2) * (gaussianPDF 0 1 x).toReal)
      = fun x => (√(2 * π))⁻¹ * rexp (-(1 / 2 - a) * x ^ 2) := by
    funext x
    rw [toReal_gaussianPDF, mul_comm, pdf_mul]
  rw [h]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

lemma integral_exp_sq {a : ℝ} (ha : a < 1 / 2) :
    ∫ g, rexp (a * g ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, pdf_mul]
  rw [integral_const_mul, integral_gaussian]
  have h : (0 : ℝ) < 1 - 2 * a := by linarith
  have e : π / (1 / 2 - a) = 2 * π / (1 - 2 * a) := by
    field_simp
  rw [e, Real.sqrt_div (by positivity)]
  have h1 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √(1 - 2 * a) := Real.sqrt_pos.2 h
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `E exp(θ X²) ≤ (1 - 2θV)^(-1/2)` for `X` sub-gaussian with proxy `V`, by writing
`exp(θ x²)` as the moment generating function of a standard gaussian at `√(2θ) x`. -/
lemma lintegral_exp_sq_le {X : Ω → ℝ} {V : ℝ≥0} (hm : Measurable X) (h : HasSubgaussianMGF X V μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : 2 * θ * V < 1) :
    ∫⁻ ω, ENNReal.ofReal (rexp (θ * X ω ^ 2)) ∂μ ≤ ENNReal.ofReal (√(1 - 2 * θ * V))⁻¹ := by
  set s := √(2 * θ) with hs
  have hs2 : s ^ 2 = 2 * θ := Real.sq_sqrt (by linarith)
  have key : ∀ x : ℝ, rexp (θ * x ^ 2) = ∫ g, rexp (s * x * g) ∂(gaussianReal 0 1) := by
    intro x
    have e := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (s * x)
    simp only [mgf, id, zero_mul, zero_add, NNReal.coe_one, one_mul] at e
    rw [e, mul_pow, hs2]
    congr 1
    ring
  have nn : ∀ (t : ℝ), 0 ≤ rexp t := fun t => (exp_pos t).le
  calc ∫⁻ ω, ENNReal.ofReal (rexp (θ * X ω ^ 2)) ∂μ
      = ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (rexp (s * X ω * g)) ∂(gaussianReal 0 1) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [key, ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
          (ae_of_all _ fun _ => nn _)]
    _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (rexp (s * X ω * g)) ∂μ ∂(gaussianReal 0 1) := by
        refine lintegral_lintegral_swap ?_
        exact Measurable.aemeasurable (by fun_prop)
    _ ≤ ∫⁻ g, ENNReal.ofReal (rexp (θ * V * g ^ 2)) ∂(gaussianReal 0 1) := by
        refine lintegral_mono fun g => ?_
        have hi : Integrable (fun ω => rexp (s * X ω * g)) μ := by
          have := h.integrable_exp_mul (s * g)
          refine this.congr (ae_of_all _ fun ω => ?_)
          show rexp (s * g * X ω) = rexp (s * X ω * g)
          ring_nf
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => nn _)]
        apply ENNReal.ofReal_le_ofReal
        have hle := h.mgf_le (s * g)
        simp only [mgf] at hle
        calc ∫ ω, rexp (s * X ω * g) ∂μ = ∫ ω, rexp (s * g * X ω) ∂μ := by
              congr 1; funext ω; ring_nf
          _ ≤ rexp (V * (s * g) ^ 2 / 2) := hle
          _ = rexp (θ * V * g ^ 2) := by rw [mul_pow, hs2]; ring_nf
    _ = ENNReal.ofReal (√(1 - 2 * θ * V))⁻¹ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_sq (by linarith))
          (ae_of_all _ fun _ => nn _), integral_exp_sq (by linarith)]
        ring_nf

lemma mgf_sq_le {X : Ω → ℝ} {V : ℝ≥0} (hm : Measurable X) (h : HasSubgaussianMGF X V μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : 2 * θ * V < 1) :
    Integrable (fun ω => rexp (θ * (fun ω => X ω ^ 2) ω)) μ ∧
      mgf (fun ω => X ω ^ 2) μ θ ≤ (√(1 - 2 * θ * V))⁻¹ := by
  have hb := lintegral_exp_sq_le hm h hθ0 hθ
  have nn : 0 ≤ᵐ[μ] fun ω => rexp (θ * X ω ^ 2) := ae_of_all _ fun _ => (exp_pos _).le
  have hmeas : AEStronglyMeasurable (fun ω => rexp (θ * X ω ^ 2)) μ :=
    (Measurable.aestronglyMeasurable (by fun_prop))
  have hi : Integrable (fun ω => rexp (θ * X ω ^ 2)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas nn).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  refine ⟨hi, ?_⟩
  simp only [mgf]
  rw [integral_eq_lintegral_of_nonneg_ae nn hmeas]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

/-- The tail of the squared norm of `d` independent coordinates of proxy `V`. -/
theorem norm_sq_tail {d : ℕ} {X : Fin d → Ω → ℝ} {V : ℝ≥0} (hV : 0 < V)
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsub : ∀ i, HasSubgaussianMGF (X i) V μ) {c : ℝ} (hc : 1 < c) :
    μ.real {ω | c ^ 2 * V * d ≤ ∑ i, X i ω ^ 2} ≤ (c ^ 2 * rexp (1 - c ^ 2)) ^ ((d : ℝ) / 2) := by
  have hc0 : 0 < c := by linarith
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  set θ : ℝ := (1 - (c⁻¹) ^ 2) / (2 * V) with hθ
  have hinv : (c⁻¹) ^ 2 < 1 := by
    have : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
    have : 0 < c⁻¹ := inv_pos.2 hc0
    nlinarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
  have h2 : 2 * θ * V = 1 - (c⁻¹) ^ 2 := by
    rw [hθ]; field_simp
  have hθ1 : 2 * θ * V < 1 := by rw [h2]; nlinarith [inv_pos.2 hc0]
  have hroot : (√(1 - 2 * θ * V))⁻¹ = c := by
    rw [h2, sub_sub_cancel, Real.sqrt_sq (inv_pos.2 hc0).le, inv_inv]
  let Y : Fin d → Ω → ℝ := fun i ω => X i ω ^ 2
  have hY : iIndepFun Y μ := hind.comp (fun _ x => x ^ 2) (fun _ => by fun_prop)
  have hYm : ∀ i, Measurable (Y i) := fun i => by fun_prop
  have hYi : ∀ i, Integrable (fun ω => rexp (θ * Y i ω)) μ := fun i =>
    (mgf_sq_le (hm i) (hsub i) hθ0 hθ1).1
  have hYb : ∀ i, mgf (Y i) μ θ ≤ c := fun i => by
    have := (mgf_sq_le (hm i) (hsub i) hθ0 hθ1).2
    rwa [hroot] at this
  have hsum := hY.integrable_exp_mul_sum hYm (s := Finset.univ) (t := θ) (fun i _ => hYi i)
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i, Y i) (c ^ 2 * V * d) hθ0 hsum
  have hset : {ω | c ^ 2 * V * d ≤ (∑ i, Y i) ω} = {ω | c ^ 2 * V * d ≤ ∑ i, X i ω ^ 2} := by
    ext ω; simp [Y, Finset.sum_apply]
  rw [hset, hY.mgf_sum hYm] at hch
  have hprod : ∏ i, mgf (Y i) μ θ ≤ c ^ d := by
    calc ∏ i, mgf (Y i) μ θ ≤ ∏ _i : Fin d, c := by
          gcongr with i _
          · exact fun i _ => mgf_nonneg
          · exact hYb i
      _ = c ^ d := by simp
  have hexp : -θ * (c ^ 2 * V * d) = (1 - c ^ 2) * ((d : ℝ) / 2) := by
    rw [hθ]; field_simp; ring
  calc μ.real {ω | c ^ 2 * V * d ≤ ∑ i, X i ω ^ 2}
      ≤ rexp (-θ * (c ^ 2 * V * d)) * ∏ i, mgf (Y i) μ θ := hch
    _ ≤ rexp ((1 - c ^ 2) * ((d : ℝ) / 2)) * c ^ d := by
        rw [hexp]; exact mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = (c ^ 2 * rexp (1 - c ^ 2)) ^ ((d : ℝ) / 2) := by
        have hp : (c ^ 2) ^ ((d : ℝ) / 2) = c ^ d := by
          rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc0.le, ← Real.rpow_natCast c d]
          congr 1
          push_cast
          ring
        rw [Real.mul_rpow (by positivity) (exp_pos _).le, ← Real.exp_mul, hp, mul_comm]

/-- A mean-zero error within 1/2 added to a variable of proxy `v` gives proxy `(√v + 1/2)²`. -/
lemma rounded_subgaussian {Y R : Ω → ℝ} {v : ℝ≥0} (hY : HasSubgaussianMGF Y v μ)
    (hR : AEMeasurable R μ) (hb : ∀ᵐ ω ∂μ, R ω ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2))
    (h0 : μ[R] = 0) :
    HasSubgaussianMGF (fun ω => Y ω + R ω) ((NNReal.sqrt v + 1 / 2) ^ 2) μ := by
  have h := hY.add (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hR hb h0)
  have e : NNReal.sqrt ((‖(1 / 2 : ℝ) - -(1 / 2)‖₊ / 2) ^ 2) = 1 / 2 := by
    rw [NNReal.sqrt_sq]
    norm_num
  rwa [e] at h

end Tail
