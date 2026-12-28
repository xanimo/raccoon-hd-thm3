/-
The least and greatest radius on a cell, for `sampler-distance.md`.

`aa2 δ c` and `bb2 δ c` are the squares of the least and greatest |y| on `cellP δ c`
(`radii_true`). `bb_sub_aa`: their difference is at most 8eK + 2e² with e = 1/2 + δ and K a
bound on the coordinates of c. `aa_lower` and `bb_upper` compare them with K.
-/
import Samp

noncomputable section

def aa2 (δ : ℝ) (c : ℤ × ℤ) : ℝ :=
  max (|(c.1 : ℝ)| - (1 / 2 + δ)) 0 ^ 2 + max (|(c.2 : ℝ)| - (1 / 2 + δ)) 0 ^ 2

def bb2 (δ : ℝ) (c : ℤ × ℤ) : ℝ :=
  (|(c.1 : ℝ)| + (1 / 2 + δ)) ^ 2 + (|(c.2 : ℝ)| + (1 / 2 + δ)) ^ 2

theorem coord_radii {e k y : ℝ} (he : 0 ≤ e) (h1 : k - e ≤ y) (h2 : y ≤ k + e) :
    max (|k| - e) 0 ^ 2 ≤ y ^ 2 ∧ y ^ 2 ≤ (|k| + e) ^ 2 := by
  have hk := le_abs_self k
  have hk' := neg_abs_le k
  refine ⟨?_, sq_le_sq' (by linarith) (by linarith)⟩
  rcases le_total (|k| - e) 0 with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg y]
  · rw [max_eq_left h]
    rcases abs_cases k with ⟨e', _⟩ | ⟨e', _⟩
    · have : |k| - e ≤ y := by linarith
      nlinarith
    · have : y ≤ -(|k| - e) := by linarith
      nlinarith

theorem radii_true {δ : ℝ} (hδ0 : 0 < δ) (c : ℤ × ℤ) {y : ℝ × ℝ} (hy : y ∈ cellP δ c) :
    aa2 δ c ≤ nsq y ∧ nsq y ≤ bb2 δ c := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hy
  have r1 := coord_radii (e := 1 / 2 + δ) (k := c.1) (y := y.1) (by linarith) (by linarith)
    (by linarith)
  have r2 := coord_radii (e := 1 / 2 + δ) (k := c.2) (y := y.2) (by linarith) (by linarith)
    (by linarith)
  unfold aa2 bb2 nsq
  exact ⟨add_le_add r1.1 r2.1, add_le_add r1.2 r2.2⟩

theorem coord_diff {e k : ℝ} (he : 0 ≤ e) :
    (|k| + e) ^ 2 - max (|k| - e) 0 ^ 2 ≤ 4 * e * |k| + e ^ 2 := by
  have hk := abs_nonneg k
  rcases le_total (|k| - e) 0 with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

theorem bb_sub_aa {δ : ℝ} (hδ0 : 0 ≤ δ) (c : ℤ × ℤ) {K : ℝ} (h1 : |(c.1 : ℝ)| ≤ K)
    (h2 : |(c.2 : ℝ)| ≤ K) :
    bb2 δ c - aa2 δ c ≤ 8 * (1 / 2 + δ) * K + 2 * (1 / 2 + δ) ^ 2 := by
  have he : 0 ≤ 1 / 2 + δ := by linarith
  have d1 := coord_diff (e := 1 / 2 + δ) (k := c.1) he
  have d2 := coord_diff (e := 1 / 2 + δ) (k := c.2) he
  unfold aa2 bb2
  nlinarith

theorem aa_lower {δ : ℝ} (c : ℤ × ℤ) {K : ℝ} (hK : 1 / 2 + δ ≤ K)
    (he : |(c.1 : ℝ)| = K ∨ |(c.2 : ℝ)| = K) : (K - (1 / 2 + δ)) ^ 2 ≤ aa2 δ c := by
  unfold aa2
  have m : max (K - (1 / 2 + δ)) 0 = K - (1 / 2 + δ) := max_eq_left (by linarith)
  rcases he with e | e
  · rw [e, m]
    nlinarith [sq_nonneg (max (|(c.2 : ℝ)| - (1 / 2 + δ)) 0)]
  · rw [e, m]
    nlinarith [sq_nonneg (max (|(c.1 : ℝ)| - (1 / 2 + δ)) 0)]

theorem bb_upper {δ : ℝ} (hδ0 : 0 ≤ δ) (c : ℤ × ℤ) {K : ℝ} (h1 : |(c.1 : ℝ)| ≤ K)
    (h2 : |(c.2 : ℝ)| ≤ K) : bb2 δ c ≤ 2 * (K + (1 / 2 + δ)) ^ 2 := by
  have a1 := abs_nonneg (c.1 : ℝ)
  have a2 := abs_nonneg (c.2 : ℝ)
  unfold bb2
  nlinarith

end

#print axioms radii_true
#print axioms bb_sub_aa
#print axioms aa_lower
#print axioms bb_upper
