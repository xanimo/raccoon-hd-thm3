/-
From the two statements ctgauss proves about its outputs to the two properties `pair_bound`
takes.

`uOf w a b` is the u of ctgauss for the coordinate a of the input (a, b): with sq = a²,
S = a² + b² and K = 2w, u = sqrt(K·(sq/S)·(−ln(S/2^254))). `ymap_abs` and `ymap_sign`: at
h = 2^-127 the coordinate of `ymap` has absolute value u and the sign of a. `CoordOK` is what
`ctgauss_pair_near` and `ctgauss_pair_correct` say of one output, by the sign of a.
`ctgauss_props`: a sampler whose two outputs are `CoordOK` on the punctured disc has the two
properties of `pair_bound`.
-/
import PairBound

open Real

noncomputable section

/-- The u of ctgauss for the coordinate a of (a, b). -/
def uOf (w : ℝ) (a b : ℤ) : ℝ :=
  Real.sqrt (2 * w * ((a : ℝ) ^ 2 / ((a : ℝ) ^ 2 + (b : ℝ) ^ 2))
    * (-Real.log (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / 2 ^ 254)))

/-- What ctgauss proves of the output o for the coordinate a. -/
def CoordOK (δ u : ℝ) (a o : ℤ) : Prop :=
  (0 ≤ a → |(o : ℝ) - u| ≤ 1 / 2 + δ ∧
    ((∀ m : ℤ, δ ≤ |u - (m + 1 / 2)|) → o = ⌊u + 1 / 2⌋)) ∧
  (a < 0 → |(o : ℝ) - -u| ≤ 1 / 2 + δ ∧
    ((∀ m : ℤ, δ ≤ |u - (m + 1 / 2)|) → o = ⌊-u + 1 / 2⌋))

theorem scaled_gen (w h P : ℝ) (hP : P ≠ 0) (h2 : h ^ 2 = 1 / P) (a b : ℝ) :
    |Real.sqrt (2 * w * (-Real.log ((a * h) ^ 2 + (b * h) ^ 2))
        / ((a * h) ^ 2 + (b * h) ^ 2)) * (a * h)|
      = Real.sqrt (2 * w * (a ^ 2 / (a ^ 2 + b ^ 2)) * (-Real.log ((a ^ 2 + b ^ 2) / P))) := by
  have ha : (a * h) ^ 2 = a ^ 2 / P := by rw [mul_pow, h2, mul_one_div]
  have hb : (b * h) ^ 2 = b ^ 2 / P := by rw [mul_pow, h2, mul_one_div]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul' _ (sq_nonneg _), ha, hb, ← add_div]
  congr 1
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · rw [h0]; simp
  · field_simp

theorem scaled_abs (w h : ℝ) (hh : h = 1 / 2 ^ 127) (a b : ℤ) :
    |Real.sqrt (2 * w * (-Real.log (((a : ℝ) * h) ^ 2 + ((b : ℝ) * h) ^ 2))
        / (((a : ℝ) * h) ^ 2 + ((b : ℝ) * h) ^ 2)) * ((a : ℝ) * h)| = uOf w a b := by
  have h2 : h ^ 2 = 1 / 2 ^ 254 := by rw [hh]; norm_num
  exact scaled_gen w h (2 ^ 254) (by positivity) h2 a b

theorem ymap_abs (w h : ℝ) (hh : h = 1 / 2 ^ 127) (k : ℤ × ℤ) :
    |(ymap w (pt h k)).1| = uOf w k.1 k.2 ∧ |(ymap w (pt h k)).2| = uOf w k.2 k.1 := by
  constructor
  · exact scaled_abs w h hh k.1 k.2
  · have e := scaled_abs w h hh k.2 k.1
    rw [add_comm (((k.2 : ℝ) * h) ^ 2)] at e
    exact e

theorem ymap_sign (w h : ℝ) (hh : 0 < h) (k : ℤ × ℤ) :
    ((0 ≤ k.1 → 0 ≤ (ymap w (pt h k)).1) ∧ (k.1 < 0 → (ymap w (pt h k)).1 ≤ 0)) ∧
    ((0 ≤ k.2 → 0 ≤ (ymap w (pt h k)).2) ∧ (k.2 < 0 → (ymap w (pt h k)).2 ≤ 0)) := by
  refine ⟨⟨fun ha => ?_, fun ha => ?_⟩, ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by exact_mod_cast ha) hh.le)
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha.le) hh.le)
  · exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by exact_mod_cast ha) hh.le)
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha.le) hh.le)

/-- A value at least δ inside the cell of c is at least δ from every half-integer. -/
theorem far_of_cell {δ v : ℝ} {c : ℤ} (hδ : 0 < δ) (h1 : (c : ℝ) - 1 / 2 + δ ≤ v)
    (h2 : v ≤ c + 1 / 2 - δ)
    (m : ℤ) : δ ≤ |v - (m + 1 / 2)| := by
  rcases le_or_gt c m with hm | hm
  · have : (c : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have : (m : ℝ) + 1 ≤ c := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem floor_of_cell {δ v : ℝ} {c : ℤ} (hδ : 0 < δ) (h1 : (c : ℝ) - 1 / 2 + δ ≤ v)
    (h2 : v ≤ c + 1 / 2 - δ) : ⌊v + 1 / 2⌋ = c := by
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-- One coordinate: within 1/2 + δ of v always, and c when v is δ inside the cell of c. -/
theorem coord_props {δ v u : ℝ} {a o : ℤ} (hδ : 0 < δ) (hu : |v| = u)
    (hs : (0 ≤ a → 0 ≤ v) ∧ (a < 0 → v ≤ 0)) (hok : CoordOK δ u a o) :
    |(o : ℝ) - v| ≤ 1 / 2 + δ ∧
      ∀ c : ℤ, (c : ℝ) - 1 / 2 + δ ≤ v → v ≤ c + 1 / 2 - δ → o = c := by
  rcases le_or_gt 0 a with ha | ha
  · have hv : v = u := by rw [← hu, abs_of_nonneg (hs.1 ha)]
    obtain ⟨n1, n2⟩ := hok.1 ha
    rw [hv]
    refine ⟨n1, fun c h1 h2 => ?_⟩
    rw [n2 (far_of_cell hδ h1 h2)]
    exact floor_of_cell hδ h1 h2
  · have hv : v = -u := by rw [← hu, abs_of_nonpos (hs.2 ha), neg_neg]
    obtain ⟨n1, n2⟩ := hok.2 ha
    rw [hv]
    refine ⟨n1, fun c h1 h2 => ?_⟩
    have far : ∀ m : ℤ, δ ≤ |u - (m + 1 / 2)| := by
      intro m
      have f := far_of_cell hδ h1 h2 (-m - 1)
      rw [← abs_neg] at f
      have e : -(-u - (((-m - 1 : ℤ) : ℝ) + 1 / 2)) = u - (m + 1 / 2) := by
        push_cast
        ring
      rwa [e] at f
    rw [n2 far]
    exact floor_of_cell hδ h1 h2

/-- The two properties of `pair_bound` from what ctgauss proves of its two outputs. -/
theorem ctgauss_props {h w δ : ℝ} {N : ℕ} {out : ℤ × ℤ → ℤ × ℤ} (hh : h = 1 / 2 ^ 127)
    (hδ : 0 < δ)
    (h1 : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      CoordOK δ (uOf w k.1 k.2) k.1 (out k).1)
    (h2 : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      CoordOK δ (uOf w k.2 k.1) k.2 (out k).2) :
    (∀ c, ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellM δ c → out k = c) ∧
    (∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k)) := by
  have hpos : 0 < h := by rw [hh]; positivity
  have key : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      (|((out k).1 : ℝ) - (ymap w (pt h k)).1| ≤ 1 / 2 + δ ∧
        ∀ c : ℤ, (c : ℝ) - 1 / 2 + δ ≤ (ymap w (pt h k)).1 →
          (ymap w (pt h k)).1 ≤ c + 1 / 2 - δ → (out k).1 = c) ∧
      (|((out k).2 : ℝ) - (ymap w (pt h k)).2| ≤ 1 / 2 + δ ∧
        ∀ c : ℤ, (c : ℝ) - 1 / 2 + δ ≤ (ymap w (pt h k)).2 →
          (ymap w (pt h k)).2 ≤ c + 1 / 2 - δ → (out k).2 = c) := by
    intro k hk a0 a1
    obtain ⟨u1, u2⟩ := ymap_abs w h hh k
    obtain ⟨s1, s2⟩ := ymap_sign w h hpos k
    exact ⟨coord_props hδ u1 s1 (h1 k hk a0 a1), coord_props hδ u2 s2 (h2 k hk a0 a1)⟩
  constructor
  · intro c k hk a0 a1 hm
    obtain ⟨⟨-, e1⟩, ⟨-, e2⟩⟩ := key k hk a0 a1
    obtain ⟨⟨m1, m2⟩, ⟨m3, m4⟩⟩ := hm
    exact Prod.ext (e1 c.1 m1 m2) (e2 c.2 m3 m4)
  · intro k hk a0 a1
    obtain ⟨⟨n1, -⟩, ⟨n2, -⟩⟩ := key k hk a0 a1
    rw [abs_le] at n1 n2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end

#print axioms ctgauss_props
