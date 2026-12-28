import MuRnd
import Seed

/-!
The arithmetic side conditions of `hd_all_retry` at the tpow2 set: q = 531628033, N = 256,
k = 5, ℓ = 4, 17 and 19 bits dropped, τ = 23, widths 2^12 and 2^41, 31 steps and 2^20
signatures. Each is the hypothesis of that name with the set's numbers in it, or a number
the right-hand side is made of.

Not here: anything that needs the matrix, the challenge map, the sampler or the hashes as Lean
objects, which is every hypothesis that is not arithmetic.
-/

namespace Tpow2

def q : ℕ := 531628033
def Pt : ℕ := 2 ^ 17
def Pw : ℕ := 2 ^ 19
def midt : ℕ := 2 ^ 16
def midw : ℕ := 2 ^ 18
def H : ℕ := 2 ^ 27
/-- Pairs of rounded gaussians in one mask: (ℓ + k)·N/2. -/
def P : ℕ := 1152
/-- The signatures of one seed node. -/
def ns : ℕ := 2 ^ 20

theorem q_eq : q = 1014 * 2 ^ 19 + 1 := by decide
theorem q_div_Pt : q / Pt = 4056 := by decide
theorem q_div_Pw : q / Pw = 1014 := by decide
theorem q_mod_Pt : q % Pt = 1 := by decide
theorem q_mod_Pw : q % Pw = 1 := by decide

instance : NeZero q := ⟨by decide⟩
instance : NeZero (q / Pt) := ⟨by decide⟩
instance : NeZero (q / Pw) := ⟨by decide⟩

theorem hPt : 0 < Pt := by decide
theorem hmidt : 2 * midt = Pt := by decide
theorem hqt : 2 * Pt ≤ q := by decide
theorem hPw : 0 < Pw := by decide
theorem hmidw : 2 * midw = Pw := by decide
theorem hqw : 2 * Pw ≤ q := by decide
theorem hH : 2 * H + 1 ≤ q := by decide
theorem hkP : P ≤ 1152 * 2 ^ 20 := by decide
theorem hk : ns * P ≤ 1152 * 2 ^ 20 := by decide
/-- One signature more does not fit `hk`. -/
theorem hk_tight : ¬ (ns + 1) * P ≤ 1152 * 2 ^ 20 := by decide

/-- The width `ymap` is given for a mask: ctgauss multiplies by 2·2^41 − 1/6. -/
noncomputable def wMask : ℝ := 2 ^ 41 - 1 / 12
/-- The same for a key or a tweak. -/
noncomputable def wKey : ℝ := 2 ^ 12 - 1 / 12

theorem hσ : (4095 : ℝ) ≤ wMask := by unfold wMask; norm_num
theorem hσ41 : wMask ≤ 2 ^ 41 := by unfold wMask; norm_num
theorem hσt : (4095 : ℝ) ≤ wKey := by unfold wKey; norm_num
theorem hσt41 : wKey ≤ 2 ^ 41 := by unfold wKey; norm_num

/-- The grid step and the band in which ctgauss may round either way. -/
noncomputable def hG : ℝ := (1 / 2) ^ 127
noncomputable def δ : ℝ := (1 / 2) ^ 128 + (1 / 2) ^ 148

theorem hh : 0 < hG := by unfold hG; positivity
theorem hNG : ((2 ^ 127 : ℕ) : ℝ) * hG = 1 := by unfold hG; norm_num
theorem hδ0 : 0 < δ := by unfold δ; positivity
theorem hδ : δ ≤ hG := by unfold δ hG; norm_num

/-- The chance of one rounded commitment under the ideal weights, as `hd_all_retry` has it. -/
theorem rhoMu_pow : rhoMu Pw H wMask ^ 640 ≤ (1 / 12 : ℝ) ^ 640 := by
  have h := rhoMu_tpow2 (w := wMask) (by unfold wMask; norm_num) (by unfold wMask; norm_num)
  have h0 : 0 ≤ rhoMu Pw H wMask := rhoMu_nonneg _ _ (by unfold wMask; norm_num)
  exact pow_le_pow_left₀ h0 (by simpa [Pw, H] using h) 640

/-- The factor of `mSeed` for one pair of a tweak, to the number of pairs of its second part. -/
theorem rhoKey_pow :
    Real.sqrt ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey H wKey) ^ 640 ≤ (1 / 128 : ℝ) ^ 640 := by
  have h := rhoKey_tpow2 (w := wKey) (by unfold wKey; norm_num) (by unfold wKey; norm_num)
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by simpa [H] using h) 640

/-- The norm bound of the MSIS term, doubled as the statement has it, at B = 90575995, the
tweak bounds √7553500 and √8934139, and 31 steps: within the 316048302.55 the set was sized
for. -/
theorem msis_bound :
    ((90575995 : ℝ) + (23 : ℕ) * ((31 : ℕ) * Real.sqrt 7553500)
        + (23 : ℕ) * ((31 : ℕ) * Real.sqrt 8934139)
        + ((23 : ℕ) * ((midt : ℝ) + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ))
          * Real.sqrt ((5 : ℕ) * (256 : ℕ)))
      + ((90575995 : ℝ) + (23 : ℕ) * ((31 : ℕ) * Real.sqrt 7553500)
        + (23 : ℕ) * ((31 : ℕ) * Real.sqrt 8934139)
        + ((23 : ℕ) * ((midt : ℝ) + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ))
          * Real.sqrt ((5 : ℕ) * (256 : ℕ))) ≤ 316048302.55 := by
  have h1 : Real.sqrt 7553500 ≤ 2748.37 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have h2 : Real.sqrt 8934139 ≤ 2989.01 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have h3 : Real.sqrt ((5 : ℕ) * (256 : ℕ)) ≤ 35.7771 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  rw [q_mod_Pt, q_mod_Pw]
  simp only [midt, midw]
  push_cast
  nlinarith [h1, h2, h3, Real.sqrt_nonneg (7553500 : ℝ), Real.sqrt_nonneg (8934139 : ℝ)]

/-- With one step more the same bound is over it, so 31 is the cap the set allows. -/
theorem msis_bound_32 :
    (316048302.55 : ℝ) < 2 * ((90575995 : ℝ) + 23 * (32 * Real.sqrt 7553500)
        + 23 * (32 * Real.sqrt 8934139) + (23 * (65536 + 1) + 262144 + 2) * Real.sqrt 1280) := by
  have h1 : (2748.36 : ℝ) ≤ Real.sqrt 7553500 := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have h2 : (2989 : ℝ) ≤ Real.sqrt 8934139 := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have h3 : (35.777 : ℝ) ≤ Real.sqrt 1280 := by
    apply Real.le_sqrt_of_sq_le; norm_num
  nlinarith [h1, h2, h3]

end Tpow2

#print axioms Tpow2.rhoMu_pow
#print axioms Tpow2.rhoKey_pow
#print axioms Tpow2.msis_bound
#print axioms Tpow2.msis_bound_32
