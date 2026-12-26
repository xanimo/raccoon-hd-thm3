/-
The polar map of `sampler-distance.md` and its inverse.

w stands for σ'². `ymap w x` is x·√(2w·(−ln s)/s) with s = |x|², `psi w y` is y·φ(|y|²) with
φ(t) = exp(−t/(4w))/√t. `psi_ymap`: psi undoes ymap on 0 < |x|² < 1. `psi_lip`: between two
points with a ≤ |y| ≤ b each coordinate of psi moves by at most
φ(a²)·(1 + b²/(2w) + b²/a²) times the distance.
-/
import Mathlib

noncomputable section

def nsq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

def ymap (w : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (2 * w * (-Real.log (nsq x)) / nsq x) * x.1,
   Real.sqrt (2 * w * (-Real.log (nsq x)) / nsq x) * x.2)

def phi (w t : ℝ) : ℝ := Real.exp (-t / (4 * w)) / Real.sqrt t

def psi (w : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (phi w (nsq y) * y.1, phi w (nsq y) * y.2)

theorem nsq_ymap {w : ℝ} (hw : 0 < w) {x : ℝ × ℝ} (h0 : 0 < nsq x) (h1 : nsq x < 1) :
    nsq (ymap w x) = 2 * w * (-Real.log (nsq x)) := by
  have hl : 0 < -Real.log (nsq x) := by
    have := Real.log_neg h0 h1
    linarith
  have hq : 0 ≤ 2 * w * (-Real.log (nsq x)) / nsq x := by positivity
  have e : nsq (ymap w x)
      = Real.sqrt (2 * w * (-Real.log (nsq x)) / nsq x) ^ 2 * nsq x := by
    simp only [ymap, nsq]
    ring
  rw [e, Real.sq_sqrt hq, div_mul_cancel₀ _ h0.ne']

/-- psi undoes ymap inside the punctured disc. -/
theorem psi_ymap {w : ℝ} (hw : 0 < w) {x : ℝ × ℝ} (h0 : 0 < nsq x) (h1 : nsq x < 1) :
    psi w (ymap w x) = x := by
  have hl : 0 < -Real.log (nsq x) := by
    have := Real.log_neg h0 h1
    linarith
  set t := 2 * w * (-Real.log (nsq x)) with ht
  have ht0 : 0 < t := by positivity
  have hphi : phi w t = Real.sqrt (nsq x) / Real.sqrt t := by
    unfold phi
    congr 1
    have : -t / (4 * w) = Real.log (nsq x) / 2 := by
      rw [ht]
      field_simp
      ring
    rw [this, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0]
    congr 1
    ring
  have hf : Real.sqrt (t / nsq x) = Real.sqrt t / Real.sqrt (nsq x) :=
    Real.sqrt_div ht0.le _
  have hs1 : Real.sqrt (nsq x) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have hs2 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  have hone : phi w t * Real.sqrt (t / nsq x) = 1 := by
    rw [hphi, hf]
    field_simp
  have hn := nsq_ymap hw h0 h1
  unfold psi
  rw [hn]
  simp only [ymap]
  refine Prod.ext ?_ ?_
  · show phi w t * (Real.sqrt (t / nsq x) * x.1) = x.1
    rw [← mul_assoc, hone, one_mul]
  · show phi w t * (Real.sqrt (t / nsq x) * x.2) = x.2
    rw [← mul_assoc, hone, one_mul]

theorem phi_pos (w : ℝ) {t : ℝ} (ht : 0 < t) : 0 < phi w t :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr ht)

theorem phi_anti {w : ℝ} (hw : 0 < w) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    phi w t ≤ phi w s := by
  unfold phi
  refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) (Real.sqrt_pos.mpr hs)
    (Real.sqrt_le_sqrt hst)
  have : 0 < 4 * w := by positivity
  rw [div_le_div_iff_of_pos_right this]
  linarith

theorem phi_deriv {w : ℝ} (hw : 0 < w) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (phi w) (-(phi w s * (1 / (4 * w) + 1 / (2 * s)))) s := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t / (4 * w)))
      (Real.exp (-s / (4 * w)) * (-1 / (4 * w))) s := by
    have : HasDerivAt (fun t : ℝ => -t / (4 * w)) (-1 / (4 * w)) s := by
      simpa using ((hasDerivAt_id s).neg).div_const (4 * w)
    exact (Real.hasDerivAt_exp _).comp s this
  have h2 := Real.hasDerivAt_sqrt hs.ne'
  have hq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h3 : HasDerivAt (phi w) _ s := h1.div h2 hq
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  convert h3 using 1
  unfold phi
  have hw' : w ≠ 0 := hw.ne'
  have hs' : s ≠ 0 := hs.ne'
  field_simp
  rw [hsq]
  ring

theorem phi_lip {w : ℝ} (hw : 0 < w) {A : ℝ} (hA : 0 < A) {s t : ℝ} (hs : A ≤ s) (ht : A ≤ t) :
    |phi w t - phi w s| ≤ phi w A * (1 / (4 * w) + 1 / (2 * A)) * |t - s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := phi w)
    (f' := fun u => -(phi w u * (1 / (4 * w) + 1 / (2 * u)))) (s := Set.Ici A)
    (C := phi w A * (1 / (4 * w) + 1 / (2 * A))) (x := s) (y := t)
    (fun u hu => (phi_deriv hw (lt_of_lt_of_le hA hu)).hasDerivWithinAt)
    (fun u hu => by
      have hu0 : 0 < u := lt_of_lt_of_le hA hu
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (phi_pos w hu0).le (by positivity))]
      have a1 := phi_anti hw hA hu
      have a2 : 1 / (2 * u) ≤ 1 / (2 * A) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Set.mem_Ici.mp hu])
      exact mul_le_mul a1 (by linarith) (by positivity) (phi_pos w hA).le)
    (convex_Ici A) hs ht
  simpa [Real.norm_eq_abs] using h

/-- Each coordinate of psi is lipschitz between points with a ≤ |y| ≤ b. -/
theorem psi_lip {w : ℝ} (hw : 0 < w) {a b : ℝ} (ha : 0 < a) {y y' : ℝ × ℝ}
    (hy : a ^ 2 ≤ nsq y) (hy' : a ^ 2 ≤ nsq y') (hyb : nsq y ≤ b ^ 2) (hyb' : nsq y' ≤ b ^ 2)
    (hb : 0 ≤ b) :
    |(psi w y).1 - (psi w y').1| ≤ phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2)
        * Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2 - y'.2) ^ 2) ∧
    |(psi w y).2 - (psi w y').2| ≤ phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2)
        * Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2 - y'.2) ^ 2) := by
  set d := Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2 - y'.2) ^ 2) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = (y.1 - y'.1) ^ 2 + (y.2 - y'.2) ^ 2 := Real.sq_sqrt (by positivity)
  have ha2 : 0 < a ^ 2 := by positivity
  have hP := phi_pos w ha2
  have c1 : |y.1 - y'.1| ≤ d := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y.2 - y'.2)]) hd0
    |> fun h => abs_le.mpr h
  have c2 : |y.2 - y'.2| ≤ d := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y.1 - y'.1)]) hd0
    |> fun h => abs_le.mpr h
  have q1 : y'.1 ^ 2 ≤ b ^ 2 := by
    unfold nsq at hyb'
    nlinarith [sq_nonneg y'.2]
  have q2 : y'.2 ^ 2 ≤ b ^ 2 := by
    unfold nsq at hyb'
    nlinarith [sq_nonneg y'.1]
  have b1 : |y'.1| ≤ b := abs_le.mpr (abs_le_of_sq_le_sq' q1 hb)
  have b2 : |y'.2| ≤ b := abs_le.mpr (abs_le_of_sq_le_sq' q2 hb)
  -- |t − t'| ≤ 2·b·d
  have ht : |nsq y - nsq y'| ≤ 2 * b * d := by
    have e : nsq y - nsq y' = (y.1 - y'.1) * (y.1 + y'.1) + (y.2 - y'.2) * (y.2 + y'.2) := by
      unfold nsq
      ring
    have cs : (nsq y - nsq y') ^ 2 ≤ d ^ 2 * ((y.1 + y'.1) ^ 2 + (y.2 + y'.2) ^ 2) := by
      rw [e, hd2]
      nlinarith [sq_nonneg ((y.1 - y'.1) * (y.2 + y'.2) - (y.2 - y'.2) * (y.1 + y'.1))]
    have s4 : (y.1 + y'.1) ^ 2 + (y.2 + y'.2) ^ 2 ≤ 4 * b ^ 2 := by
      unfold nsq at hyb hyb'
      nlinarith [sq_nonneg (y.1 - y'.1), sq_nonneg (y.2 - y'.2)]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |> fun h => abs_le.mpr h
    nlinarith [mul_le_mul_of_nonneg_left s4 (sq_nonneg d)]
  have hl := phi_lip hw ha2 hy' hy
  have hphi : phi w (nsq y) ≤ phi w (a ^ 2) := phi_anti hw ha2 hy
  have hphi0 : 0 < phi w (nsq y) := phi_pos w (lt_of_lt_of_le ha2 hy)
  set C := phi w (a ^ 2) * (1 / (4 * w) + 1 / (2 * a ^ 2)) with hC
  have hC0 : 0 ≤ C := mul_nonneg hP.le (by positivity)
  have hdiff : |phi w (nsq y) - phi w (nsq y')| ≤ C * (2 * b * d) :=
    le_trans hl (mul_le_mul_of_nonneg_left ht hC0)
  have tot : phi w (a ^ 2) * d + b * (C * (2 * b * d))
      = phi w (a ^ 2) * (1 + b ^ 2 / (2 * w) + b ^ 2 / a ^ 2) * d := by
    rw [hC]
    field_simp
    ring
  have one : ∀ u u' : ℝ, |u - u'| ≤ d → |u'| ≤ b →
      |phi w (nsq y) * u - phi w (nsq y') * u'| ≤ phi w (a ^ 2) * d + b * (C * (2 * b * d)) := by
    intro u u' h1 h2
    have e : phi w (nsq y) * u - phi w (nsq y') * u'
        = phi w (nsq y) * (u - u') + u' * (phi w (nsq y) - phi w (nsq y')) := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hphi0]
      exact mul_le_mul hphi h1 (abs_nonneg _) hP.le
    · rw [abs_mul]
      exact mul_le_mul h2 hdiff (abs_nonneg _) hb
  rw [← tot]
  exact ⟨one _ _ c1 b1, one _ _ c2 b2⟩

end

#print axioms psi_ymap
#print axioms psi_lip
