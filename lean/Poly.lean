/-
The ring: polynomials over Z_q acting on k polynomials of N coefficients, with x acting as
the negacyclic shift, so the action is that of Z_q[x]/(x^N+1).
-/
import Concrete

open Polynomial

variable {q N k : ℕ} [NeZero q] [NeZero N]

instance {ι : Type*} : Module (ZMod q) (MV q ι) := inferInstanceAs (Module (ZMod q) (ι → ZMod q))

/-- Multiplication by x on each polynomial: coefficients move up one place and the top one
comes back negated. -/
def shift : MV q (Fin k × Fin N) →ₗ[ZMod q] MV q (Fin k × Fin N) where
  toFun v := fun x => (if x.2 = 0 then -1 else 1) * v (x.1, x.2 - 1)
  map_add' a b := by
    funext x
    change _ * (a _ + b _) = _ * a _ + _ * b _
    ring
  map_smul' c a := by
    funext x
    change _ * (c * a _) = c * (_ * a _)
    ring

theorem cabs_shift (v : MV q (Fin k × Fin N)) (x : Fin k × Fin N) :
    cabs (shift v x) = cabs (v (x.1, x.2 - 1)) := by
  change cabs ((if x.2 = 0 then -1 else 1) * v (x.1, x.2 - 1)) = _
  split_ifs
  · rw [neg_one_mul, cabs_neg]
  · rw [one_mul]

/-- The shift keeps the norm. -/
theorem norm_shift (v : MV q (Fin k × Fin N)) : ‖shift v‖ = ‖v‖ := by
  rw [norm_MV, norm_MV]
  congr 1
  simp only [cabs_shift]
  exact (Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.subRight (1 : Fin N))).sum_comp
    (fun x => cabs (v x) ^ 2)

/-- So does any power of it. -/
theorem shift_pow (d : ℕ) (v : MV q (Fin k × Fin N)) : ‖(shift ^ d) v‖ = ‖v‖ := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ', mul_apply_eq_comp, norm_shift, ih]

noncomputable instance : Module (ZMod q)[X] (MV q (Fin k × Fin N)) :=
  Module.compHom _ (aeval (shift (q := q) (N := N) (k := k))).toRingHom

theorem poly_smul (f : (ZMod q)[X]) (v : MV q (Fin k × Fin N)) : f • v = aeval shift f v := rfl

/-- A constant acts on coefficients. -/
theorem C_smul' (a : ZMod q) (v : MV q (Fin k × Fin N)) : (C a : (ZMod q)[X]) • v = fun i => a * v i := by
  rw [poly_smul, aeval_C]; rfl

/-- ±x^d keeps the norm. -/
theorem norm_monomial (d : ℕ) (v : MV q (Fin k × Fin N)) : ‖(X ^ d : (ZMod q)[X]) • v‖ = ‖v‖ := by
  rw [poly_smul, map_pow, aeval_X, shift_pow]

/-- A challenge that is a sum of τ terms ±x^d lengthens a vector by at most τ. -/
theorem chal_poly {ι : Type*} (s : Finset ι) (u : ι → (ZMod q)[X])
    (hu : ∀ i ∈ s, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) (v : MV q (Fin k × Fin N)) :
    ‖(∑ i ∈ s, u i) • v‖ ≤ s.card * ‖v‖ := by
  refine chal_norm s u v fun i hi => ?_
  obtain ⟨d, h | h⟩ := hu i hi
  · rw [h, norm_monomial]
  · rw [h, neg_smul, norm_neg, norm_monomial]

section wrap
open Fin.NatCast Fin.CommRing

/-- d ≤ N shifts negate the coefficients that came round. -/
theorem shift_pow_apply {N' : ℕ} (d : ℕ) (hd : d ≤ N' + 1) (v : MV q (Fin k × Fin (N' + 1)))
    (x : Fin k × Fin (N' + 1)) :
    (shift ^ d) v x = (if x.2.val < d then -1 else 1) * v (x.1, x.2 - (d : Fin (N' + 1))) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (if x.2 = 0 then -1 else 1) * (shift ^ d) v (x.1, x.2 - 1) = _
    rw [ih (by omega)]
    have hsub : x.2 - 1 - (d : Fin (N' + 1)) = x.2 - ((d + 1 : ℕ) : Fin (N' + 1)) := by
      push_cast; ring
    simp only [hsub]
    by_cases h0 : x.2 = 0
    · have hv : (x.2 - 1 : Fin (N' + 1)).val = N' := by rw [Fin.coe_sub_one]; simp [h0]
      have h1 : ¬ (N' < d) := by omega
      simp [h0, hv, h1]
    · have hv : (x.2 - 1 : Fin (N' + 1)).val = x.2.val - 1 := by rw [Fin.coe_sub_one]; simp [h0]
      have hpos : 0 < x.2.val := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
      have h1 : (x.2.val - 1 < d) ↔ (x.2.val < d + 1) := by omega
      simp [h0, hv, h1]

end wrap

/-- x^N acts as −1, so the action is that of Z_q[x]/(x^N+1). -/
theorem X_pow_N (v : MV q (Fin k × Fin N)) : (X ^ N + 1 : (ZMod q)[X]) • v = 0 := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [add_smul, one_smul, poly_smul, map_pow, aeval_X]
  funext x
  change (shift ^ (N' + 1)) v x + v x = 0
  rw [shift_pow_apply (N' + 1) le_rfl]
  have hx : x.2.val ≤ N' := Nat.lt_succ_iff.mp x.2.isLt
  simp [hx]

/-- Theorem 3's conversion in Z_q[x]/(x^N+1): ℓ polynomials for s and z, k for t and w,
the reference rounding, and a challenge that is a sum of τ terms ±x^d. -/
theorem raccoon_forgery {ℓ Pt Pw midt midw : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
    {Msg ι : Type*}
    (H HA : MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → (ZMod q)[X])
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q) (hPw : 0 < Pw)
    (t tρ e' : MV q (Fin k × Fin N)) (s' : MV q (Fin ℓ × Fin N)) (μ μρ : Msg)
    (σ : (ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))
    (s : Finset ι) (u : ι → (ZMod q)[X])
    (hu : ∀ i ∈ s, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) (hc : σ.1 = ∑ i ∈ s, u i)
    (htρ : tρ = t + A s' + e')
    (hHA : ∀ w, HA (tρ, μ, w) = H (t, μρ, w))
    (hv : verify HA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
      (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B tρ μ σ) :
    verify H A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
      (pairSemi (Pw : ℝ) (Nat.cast_nonneg _))
      (B + s.card * ‖s'‖ + s.card * ‖e'‖ + (3 * s.card * Pt + 2 * Pw) * Real.sqrt (k * N)) t μρ
      (conv A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) tρ t (-s') σ) := by
  have := concrete_forgery H HA A (C (Pt : ZMod q)) (s.card : ℝ) B hPt hmidt hqt hPw
    (fun v => C_smul' _ v) t tρ e' s' μ μρ σ (Nat.cast_nonneg _)
    (fun x => by rw [hc]; exact chal_poly s u hu x) (fun x => by rw [hc]; exact chal_poly s u hu x)
    htρ hHA hv
  simpa using this

/-- The tightened conversion in Z_q[x]/(x^N+1): a forgery under the rerandomized key gives
z' and a residual for the base key within
B + τ‖s'‖ + τ‖e'‖ + (τ·(2^(νt−1) + q mod 2^νt) + 2^(νw−1) + 2·(q mod 2^νw))·√(kN). -/
theorem raccoon_residual {ℓ Pt Pw midt midw : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
    {Msg ι : Type*}
    (H HA : MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → (ZMod q)[X])
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (t tρ e' : MV q (Fin k × Fin N)) (s' : MV q (Fin ℓ × Fin N)) (μ μρ : Msg)
    (σ : (ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))
    (s : Finset ι) (u : ι → (ZMod q)[X])
    (hu : ∀ i ∈ s, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) (hc : σ.1 = ∑ i ∈ s, u i)
    (htρ : tρ = t + A s' + e')
    (hHA : ∀ w, HA (tρ, μ, w) = H (t, μρ, w))
    (hv : verify HA A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
      (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B tρ μ σ) :
    rverify H A (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one)
      (B + s.card * ‖s'‖ + s.card * ‖e'‖
        + (s.card * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
      t μρ (σ.1, σ.2.1 - σ.1 • s',
        commit A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) tρ σ) := by
  have := concrete_residual H HA A (C (Pt : ZMod q)) (s.card : ℝ) B hPt hmidt hqt hPw hmidw hqw
    (fun v => C_smul' _ v) t tρ e' s' μ μρ σ (Nat.cast_nonneg _)
    (fun x => by rw [hc]; exact chal_poly s u hu x) (fun x => by rw [hc]; exact chal_poly s u hu x)
    htρ hHA hv
  simpa using this

#print axioms raccoon_residual
#print axioms X_pow_N
#print axioms raccoon_forgery
