/-
μ of `hd_all` for a mask laid out in pairs.

`pair_weight`: the pairs c of the box with rnd1 (s1 + c.1) = r1 and rnd1 (s2 + c.2) = r2 weigh
at most `rhoMu`, which is (2P)²/(2πw) + 4·exp(−H²/2w)/π for any H with 2H + 1 ≤ q.
`mu_le`: the P pairs are indexed by κ ⊕ J, the pairs of κ give any vector va and each pair
of J gives two coefficients of E. the weight of the draws with rndV (va + E) = w is at most
rhoMu to the size of J.
-/
import Mu
import Res

open Finset

noncomputable section

/-- The weight left to one pair of the mask by two rounded coefficients. -/
def rhoMu (P H : ℕ) (w : ℝ) : ℝ :=
  ((2 * P : ℕ) : ℝ) * ((2 * P : ℕ) : ℝ) / (2 * Real.pi * w)
    + 4 * Real.exp (-(H : ℝ) ^ 2 / (2 * w)) / Real.pi

theorem rhoMu_nonneg (P H : ℕ) {w : ℝ} (hw : 0 < w) : 0 ≤ rhoMu P H w := by
  unfold rhoMu
  have := Real.pi_pos
  positivity

open Classical in
theorem pair_weight {q P mid : ℕ} [NeZero q] {w : ℝ} (hw : 0 < w) (hP : 0 < P)
    (hmid : mid ≤ P) (hq : 2 * P ≤ q) (H M : ℕ) (hH : 2 * H + 1 ≤ q) (s1 s2 : ZMod q)
    (r1 r2 : ZMod (q / P)) :
    ∑ c ∈ (boxI M).filter (fun c : ℤ × ℤ => rnd1 q P mid (s1 + (c.1 : ZMod q)) = r1
        ∧ rnd1 q P mid (s2 + (c.2 : ZMod q)) = r2), Qid w c ≤ rhoMu P H w := by
  have hc : ∀ (s : ZMod q) (r : ZMod (q / P)), ((Finset.Icc (-(H : ℤ)) H).filter
      (fun u : ℤ => rnd1 q P mid (s + (u : ZMod q)) = r)).card ≤ 2 * P := by
    intro s r
    have h := res_count H hH s (Finset.univ.filter (fun x : ZMod q => rnd1 q P mid x = r))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.trans (rnd1_fibre q P mid hP hmid hq r)
  have h := res_weight hw H M (2 * P) (2 * P)
    (fun u : ℤ => rnd1 q P mid (s1 + (u : ZMod q)) = r1)
    (fun u : ℤ => rnd1 q P mid (s2 + (u : ZMod q)) = r2)
    (by convert hc s1 r1) (by convert hc s2 r2)
  unfold rhoMu
  convert h

theorem Qid_sum_le (w : ℝ) (T : Finset (ℤ × ℤ)) : ∑ c ∈ T, Qid w c ≤ 1 := by
  have h := pre_sum_le w T
  have : ∑ c ∈ T, Qid w c
      = (∑ c ∈ T, (MeasureTheory.volume (pre w (cell c))).toReal) / Real.pi := by
    simp only [Qid, Finset.sum_div]
  rw [this, div_le_one Real.pi_pos]
  exact h

open Classical in
theorem mu_le {q P mid Pn : ℕ} [NeZero q] {κ J ι : Type} [Fintype κ] [Fintype J]
    [DecidableEq κ] [DecidableEq J] {w : ℝ} (hw : 0 < w) (hP : 0 < P) (hmid : mid ≤ P)
    (hq : 2 * P ≤ q) (H M : ℕ) (hH : 2 * H + 1 ≤ q) (e : κ ⊕ J ≃ Fin Pn)
    (va : (κ → ℤ × ℤ) → MV q ι) (E : (J → ℤ × ℤ) → MV q ι) (i1 i2 : J → ι)
    (hE1 : ∀ b j, E b (i1 j) = ((b j).1 : ZMod q))
    (hE2 : ∀ b j, E b (i2 j) = ((b j).2 : ZMod q)) (v : MV (q / P) ι) :
    ∑ g ∈ (Fintype.piFinset fun _ : Fin Pn => boxI M).filter
        (fun g => rndV q P mid (va (fun i => g (e (Sum.inl i)))
          + E (fun j => g (e (Sum.inr j)))) = v), ∏ j, Qid w (g j)
      ≤ rhoMu P H w ^ Fintype.card J := by
  set T := boxI M with hT
  let F : (κ → ℤ × ℤ) → J → Finset (ℤ × ℤ) := fun a j =>
    T.filter (fun c : ℤ × ℤ => rnd1 q P mid (va a (i1 j) + (c.1 : ZMod q)) = v (i1 j)
      ∧ rnd1 q P mid (va a (i2 j) + (c.2 : ZMod q)) = v (i2 j))
  have hsplit := mu_split (κ := κ) (J := J) T (Qid w) (fun c _ => Qid_nonneg w c)
    (Qid_sum_le w T) (rhoMu P H w) (rhoMu_nonneg P H hw) F (by
      intro a j
      have e1 : T.filter (fun c => c ∈ F a j) = F a j := by
        ext c
        simp only [F, Finset.mem_filter]
        tauto
      rw [e1]
      exact pair_weight hw hP hmid hq H M hH _ _ _ _)
  refine le_trans ?_ hsplit
  let Φ : (Fin Pn → ℤ × ℤ) ≃ (κ → ℤ × ℤ) × (J → ℤ × ℤ) :=
    ((e.arrowCongr (Equiv.refl (ℤ × ℤ))).symm).trans (Equiv.sumArrowEquivProdArrow κ J (ℤ × ℤ))
  have hΦ1 : ∀ g i, (Φ g).1 i = g (e (Sum.inl i)) := fun _ _ => rfl
  have hΦ2 : ∀ g j, (Φ g).2 j = g (e (Sum.inr j)) := fun _ _ => rfl
  have hprod : ∀ g : Fin Pn → ℤ × ℤ, ∏ j, Qid w (g j)
      = (∏ i, Qid w ((Φ g).1 i)) * ∏ j, Qid w ((Φ g).2 j) := by
    intro g
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    rfl
  have hmem : ∀ g : Fin Pn → ℤ × ℤ, (g ∈ Fintype.piFinset fun _ : Fin Pn => T)
      ↔ ((Φ g).1 ∈ Fintype.piFinset fun _ : κ => T)
        ∧ ((Φ g).2 ∈ Fintype.piFinset fun _ : J => T) := by
    intro g
    simp only [Fintype.mem_piFinset, hΦ1, hΦ2]
    constructor
    · exact fun h => ⟨fun i => h _, fun j => h _⟩
    · intro h p
      obtain ⟨x, rfl⟩ := e.surjective p
      cases x with
      | inl i => exact h.1 i
      | inr j => exact h.2 j
  calc ∑ g ∈ (Fintype.piFinset fun _ : Fin Pn => T).filter
        (fun g => rndV q P mid (va (fun i => g (e (Sum.inl i)))
          + E (fun j => g (e (Sum.inr j)))) = v), ∏ j, Qid w (g j)
      ≤ ∑ g ∈ (Fintype.piFinset fun _ : Fin Pn => T).filter
        (fun g => ∀ j, (Φ g).2 j ∈ F (Φ g).1 j), ∏ j, Qid w (g j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro g hg
          obtain ⟨hgT, hgv⟩ := Finset.mem_filter.mp hg
          refine Finset.mem_filter.mpr ⟨hgT, fun j => ?_⟩
          have h1 := congrFun hgv (i1 j)
          have h2 := congrFun hgv (i2 j)
          simp only [rndV, MV.add_apply, hE1, hE2] at h1 h2
          simp only [F, Finset.mem_filter, hΦ2]
          exact ⟨(Fintype.mem_piFinset.mp hgT) _, h1, h2⟩
        · intro g _ _
          exact Finset.prod_nonneg fun j _ => Qid_nonneg w _
    _ = ∑ ab ∈ ((Fintype.piFinset fun _ : κ => T) ×ˢ (Fintype.piFinset fun _ : J => T)).filter
          (fun ab => ∀ j, ab.2 j ∈ F ab.1 j),
          (∏ i, Qid w (ab.1 i)) * ∏ j, Qid w (ab.2 j) := by
        apply Finset.sum_equiv Φ
        · intro g
          simp only [Finset.mem_filter, Finset.mem_product, hmem]
        · intro g _
          exact hprod g
    _ = ∑ a ∈ Fintype.piFinset fun _ : κ => T,
          ∑ b ∈ (Fintype.piFinset fun _ : J => T).filter (fun b => ∀ j, b j ∈ F a j),
            (∏ i, Qid w (a i)) * ∏ j, Qid w (b j) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_filter]

/-- Two coefficients of the vector for each pair. -/
def layE {q : ℕ} {J ι : Type} (f : ι ≃ J × Bool) (b : J → ℤ × ℤ) : MV q ι :=
  fun i => if (f i).2 then ((b (f i).1).2 : ZMod q) else ((b (f i).1).1 : ZMod q)

theorem layE_fst {q : ℕ} {J ι : Type} (f : ι ≃ J × Bool) (b : J → ℤ × ℤ) (j : J) :
    layE (q := q) f b (f.symm (j, false)) = ((b j).1 : ZMod q) := by
  simp [layE]

theorem layE_snd {q : ℕ} {J ι : Type} (f : ι ≃ J × Bool) (b : J → ℤ × ℤ) (j : J) :
    layE (q := q) f b (f.symm (j, true)) = ((b j).2 : ZMod q) := by
  simp [layE]

/-- `rhoMu` at 19 bits dropped with H = 2^27, for 2^41 − 1 ≤ w ≤ 2^41: the sampler's w is
σ'² − 1/12. -/
theorem rhoMu_tpow2 {w : ℝ} (hlo : 2 ^ 41 - 1 ≤ w) (hhi : w ≤ 2 ^ 41) :
    rhoMu (2 ^ 19) (2 ^ 27) w ≤ 1 / 12 := by
  unfold rhoMu
  have hw : (0 : ℝ) < w := by linarith [show (1 : ℝ) < 2 ^ 41 by norm_num]
  have hpi := Real.pi_gt_three
  have he : Real.exp (-((2 ^ 27 : ℕ) : ℝ) ^ 2 / (2 * w)) ≤ 1 / 4097 := by
    have e1 : -((2 ^ 27 : ℕ) : ℝ) ^ 2 / (2 * w) ≤ -4096 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    refine (Real.exp_le_exp.mpr e1).trans ?_
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by norm_num)
    have := Real.add_one_le_exp (4096 : ℝ)
    linarith
  have h1 : ((2 * 2 ^ 19 : ℕ) : ℝ) * ((2 * 2 ^ 19 : ℕ) : ℝ) / (2 * Real.pi * w)
      ≤ 2 ^ 40 / (2 * 3.14 * (2 ^ 41 - 1)) := by
    push_cast
    rw [show (1048576 : ℝ) * 1048576 = 2 ^ 40 by norm_num]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    have := Real.pi_gt_d2
    nlinarith
  have h2 : 4 * Real.exp (-((2 ^ 27 : ℕ) : ℝ) ^ 2 / (2 * w)) / Real.pi
      ≤ 4 * (1 / 4097) / 3 := by
    apply div_le_div₀ (by norm_num) (by linarith) (by norm_num) hpi.le
  refine (add_le_add h1 h2).trans ?_
  norm_num

end

#print axioms mu_le
#print axioms rhoMu_tpow2
