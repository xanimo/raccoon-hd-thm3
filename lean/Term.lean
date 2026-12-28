/-
One term of the χ² sum from a bound on the count, for `sampler-distance.md`.

`hit_term`: if |n·h² − A| ≤ α + β + γ then the term of the cell is at most
2/(π(1 − |ε|)²)·(((1 + η)·α² + 2(1 + 1/η)·(β² + γ²))/A + ε²·A). `unhit_term`: a cell with no
grid point has term A/π.
-/
import Chi

noncomputable section

theorem sq_split {α x η : ℝ} (hη : 0 < η) :
    (α + x) ^ 2 ≤ (1 + η) * α ^ 2 + (1 + 1 / η) * x ^ 2 := by
  have e : (1 + η) * α ^ 2 + (1 + 1 / η) * x ^ 2 - (α + x) ^ 2 = (η * α - x) ^ 2 / η := by
    field_simp
    ring
  have : 0 ≤ (η * α - x) ^ 2 / η := by positivity
  linarith

theorem hit_term {n nD h A ε α β γ η : ℝ} (hA : 0 < A) (hε : |ε| < 1)
    (hD : nD * h ^ 2 = Real.pi * (1 + ε)) (hη : 0 < η) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hd : |n * h ^ 2 - A| ≤ α + β + γ) :
    (n / nD - A / Real.pi) ^ 2 / (A / Real.pi)
      ≤ 2 / (Real.pi * (1 - |ε|) ^ 2)
        * (((1 + η) * α ^ 2 + 2 * (1 + 1 / η) * (β ^ 2 + γ ^ 2)) / A + ε ^ 2 * A) := by
  refine (cell_alg n nD h A ε hA hε hD).trans ?_
  have hpos : 0 < 2 / (Real.pi * (1 - |ε|) ^ 2) := by
    have : 0 < 1 - |ε| := by linarith
    have := Real.pi_pos
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  have h1 : (n * h ^ 2 - A) ^ 2 ≤ (α + (β + γ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have h2 := sq_split (α := α) (x := β + γ) hη
  have h3 : (β + γ) ^ 2 ≤ 2 * (β ^ 2 + γ ^ 2) := by nlinarith [sq_nonneg (β - γ)]
  have h4 : (1 + 1 / η) * (β + γ) ^ 2 ≤ 2 * (1 + 1 / η) * (β ^ 2 + γ ^ 2) := by
    have : 0 ≤ 1 + 1 / η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 this]
  have h5 : (n * h ^ 2 - A) ^ 2 ≤ (1 + η) * α ^ 2 + 2 * (1 + 1 / η) * (β ^ 2 + γ ^ 2) := by
    linarith
  have := div_le_div_of_nonneg_right h5 hA.le
  linarith

theorem unhit_term {nD A : ℝ} (hA : 0 < A) :
    (0 / nD - A / Real.pi) ^ 2 / (A / Real.pi) = A / Real.pi := by
  have := Real.pi_pos
  field_simp
  ring

end

#print axioms hit_term
#print axioms unhit_term
