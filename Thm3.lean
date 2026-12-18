/-
The algebra of the repair of theorem 3 of eprint 2026/380.

Covers: the simulated signature is the rerandomized signer's, the converted
forgery passes the base hash check, and its norm is at most B plus a slack.
Does not cover: the random oracle argument or the advantage bound.

Elements are abstract: `L` holds s and z, `M` holds t, e, w and the hints.
`p` is 2^νt. `rnd` is rounding to the top bits, and `up` scales a hint by 2^νw.
The norm on `M` is any group seminorm, which the centred ℓ2 norm mod q is.
-/
import Mathlib

variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]

section algebra
variable [AddCommGroup M] [Module R M]

/-- The signing oracle's answer, shifted by c·s', is c·(s+s') + r. -/
theorem sign_sim (c : R) (s s' r z : L) (hz : z = c • s + r) :
    z + c • s' = c • (s + s') + r := by
  rw [hz, smul_add]; abel

/-- The base verifier recomputes w from the converted hint, whatever rounding is. -/
theorem base_recomputes (rnd : M → M) (X' w : M) : rnd X' + (w - rnd X') = w := by
  abel

/-- X − X' = c·(δ_ρ − δ − e'). -/
theorem diff_identity (A : L →ₗ[R] M) (p c : R) (t tρ th thρ δ δρ e' : M) (s' z z' : L)
    (htρ : tρ = t + A s' + e') (hth : p • th = t - δ) (hthρ : p • thρ = tρ - δρ)
    (hz : z' = z - c • s') :
    (A z - (p * c) • thρ) - (A z' - (p * c) • th) = c • (δρ - δ - e') := by
  rw [mul_comm p c, mul_smul, mul_smul, hth, hthρ, hz, htρ, map_sub, map_smul]
  simp only [smul_sub, smul_add]
  abel

end algebra

section norm
variable [SeminormedAddCommGroup M] [Module R M]

/-- The converted forgery (z', h') has norm at most B plus the slack.
`N` is the norm of the pair (z, 2^νw·h). `ε` and `ε'` are what rounding drops from X and X'. -/
theorem forgery_norm (A : L →ₗ[R] M) (N : AddGroupSeminorm (L × M))
    (hN : ∀ y : M, N (0, y) ≤ ‖y‖)
    (p c : R) (t tρ th thρ δ δρ e' : M) (s' z z' : L)
    (rnd up : M → M) (hup : ∀ a b, up (a - b) = up a - up b)
    (w h h' ε ε' : M) (B : ℝ)
    (htρ : tρ = t + A s' + e') (hth : p • th = t - δ) (hthρ : p • thρ = tρ - δρ)
    (hz : z' = z - c • s')
    (hε : up (rnd (A z - (p * c) • thρ)) = (A z - (p * c) • thρ) - ε)
    (hε' : up (rnd (A z' - (p * c) • th)) = (A z' - (p * c) • th) - ε')
    (hw : w = rnd (A z - (p * c) • thρ) + h)
    (hh' : h' = w - rnd (A z' - (p * c) • th))
    (hB : N (z, up h) ≤ B) :
    N (z', up h') ≤ B + N (c • s', c • e') + ‖c • (δρ - δ)‖ + ‖ε‖ + ‖ε'‖ := by
  have hd := diff_identity A p c t tρ th thρ δ δρ e' s' z z' htρ hth hthρ hz
  have hh : up h' - up h = c • (δρ - δ - e') - (ε - ε') := by
    have : h' - h = rnd (A z - (p * c) • thρ) - rnd (A z' - (p * c) • th) := by
      rw [hh', hw]; abel
    rw [← hup, this, hup, hε, hε', ← hd]; abel
  have hsplit : (z', up h') = (z, up h) + (-(c • s'), -(c • e'))
      + ((0 : L), c • (δρ - δ) - (ε - ε')) := by
    ext
    · simp [hz, sub_eq_add_neg]
    · have : up h' = up h + (c • (δρ - δ - e') - (ε - ε')) := by rw [← hh]; abel
      simp only [Prod.snd_add, this, smul_sub]; abel
  have h1 : N (-(c • s'), -(c • e')) = N (c • s', c • e') := by
    rw [← Prod.neg_mk, map_neg_eq_map]
  have h2 : N ((0 : L), c • (δρ - δ) - (ε - ε')) ≤ ‖c • (δρ - δ)‖ + ‖ε‖ + ‖ε'‖ := by
    refine (hN _).trans ?_
    calc ‖c • (δρ - δ) - (ε - ε')‖ ≤ ‖c • (δρ - δ)‖ + ‖ε - ε'‖ := norm_sub_le _ _
      _ ≤ ‖c • (δρ - δ)‖ + (‖ε‖ + ‖ε'‖) := by gcongr; exact norm_sub_le _ _
      _ = _ := by ring
  rw [hsplit]
  calc N ((z, up h) + (-(c • s'), -(c • e')) + ((0 : L), c • (δρ - δ) - (ε - ε')))
      ≤ N ((z, up h) + (-(c • s'), -(c • e'))) + N ((0 : L), c • (δρ - δ) - (ε - ε')) :=
        map_add_le_add N _ _
    _ ≤ N (z, up h) + N (-(c • s'), -(c • e')) + N ((0 : L), c • (δρ - δ) - (ε - ε')) := by
        gcongr; exact map_add_le_add N _ _
    _ ≤ B + N (c • s', c • e') + ‖c • (δρ - δ)‖ + ‖ε‖ + ‖ε'‖ := by
        rw [h1]; linarith

end norm

#print axioms forgery_norm
