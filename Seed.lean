/-
m of `hd_all` when a seed is the sampler's inputs.

`law_set`: with Σ P²/Q ≤ 1 + ε over T, the chance that the output lies in F is at most
√((1 + ε)·ρ) for ρ the weight of F under Q. `res_law`: so the chance that the sampler's pair
has two given residues mod q is at most √((1 + ε)·rhoKey). `split_count` counts the draws
indexed by Ja ⊕ Jb with each draw of Jb held to a set that depends on the draws of Ja.
`seed_count`: seeds are sent to such draws with at most c seeds on one, the pairs of Ja give
any vector va and each pair of Jb gives two coefficients of E. the seeds with va + E = v are
at most c·|Ω|^(|Ja| + |Jb|)·ρ^|Jb|. `hm_seed` is that for the key of `pkU`.
-/
import Mu
import Res
import Whole

open Finset Classical

noncomputable section

/-- The weight left to one pair by two residues. -/
def rhoKey (H : ℕ) (w : ℝ) : ℝ :=
  ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (2 * Real.pi * w)
    + 4 * Real.exp (-(H : ℝ) ^ 2 / (2 * w)) / Real.pi

theorem rhoKey_nonneg (H : ℕ) {w : ℝ} (hw : 0 < w) : 0 ≤ rhoKey H w := by
  unfold rhoKey
  have := Real.pi_pos
  positivity

theorem law_set {Ω α : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq α] (out : Ω → α) (T : Finset α)
    (Q : α → ℝ) (hT : ∀ ω, out ω ∈ T) (hQ : ∀ c ∈ T, 0 < Q c) {ε : ℝ}
    (hx : ∑ c ∈ T, law out c ^ 2 / Q c ≤ 1 + ε) (F : Finset α) (ρ : ℝ)
    (hρ : ∑ c ∈ T.filter (fun c => c ∈ F), Q c ≤ ρ) :
    ((univ.filter fun ω => out ω ∈ F).card : ℝ) / Fintype.card Ω
      ≤ Real.sqrt ((1 + ε) * ρ) := by
  set s := T.filter (fun c => c ∈ F) with hs
  have hcard : ((univ.filter fun ω => out ω ∈ F).card : ℝ) / Fintype.card Ω
      = ∑ c ∈ s, law out c := by
    have h := Finset.card_eq_sum_card_fiberwise (f := out) (s := univ.filter fun ω => out ω ∈ F)
      (t := s) (fun ω hω => Finset.mem_filter.mpr ⟨hT ω, (Finset.mem_filter.mp hω).2⟩)
    rw [h]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c hc => ?_
    have e : (univ.filter fun ω => out ω ∈ F).filter (fun ω => out ω = c)
        = univ.filter (fun ω => out ω = c) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ (Finset.mem_filter.mp hc).2, h⟩
    rw [e]
    rfl
  rw [hcard]
  have h0 : 0 ≤ ∑ c ∈ s, law out c := Finset.sum_nonneg fun c _ => law_nonneg out c
  have hQs : ∀ c ∈ s, 0 < Q c := fun c hc => hQ c (Finset.mem_filter.mp hc).1
  have hsum : ∑ c ∈ s, law out c ^ 2 / Q c ≤ 1 + ε := by
    refine le_trans ?_ hx
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro c hc _
    exact div_nonneg (sq_nonneg _) (hQ c hc).le
  have hρ0 : 0 ≤ ∑ c ∈ s, Q c := Finset.sum_nonneg fun c hc => (hQs c hc).le
  have h1 : 0 ≤ 1 + ε := le_trans (Finset.sum_nonneg fun c hc =>
    div_nonneg (sq_nonneg _) (hQs c hc).le) hsum
  have key : (∑ c ∈ s, law out c) ^ 2 ≤ (1 + ε) * ρ := by
    rcases s.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty] at hρ ⊢
      nlinarith
    · have hpos : 0 < ∑ c ∈ s, Q c := Finset.sum_pos hQs hne
      have h := Finset.sq_sum_div_le_sum_sq_div s (fun c => law out c) hQs
      rw [div_le_iff₀ hpos] at h
      calc (∑ c ∈ s, law out c) ^ 2 ≤ (∑ c ∈ s, law out c ^ 2 / Q c) * ∑ c ∈ s, Q c := h
        _ ≤ (1 + ε) * ρ := mul_le_mul hsum hρ hρ0 h1
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)

/-- The pairs of the box with two given residues. -/
def resSet (q M : ℕ) (s1 s2 : ZMod q) : Finset (ℤ × ℤ) :=
  (boxI M).filter (fun c : ℤ × ℤ => (c.1 : ZMod q) = s1 ∧ (c.2 : ZMod q) = s2)

theorem resSet_weight {q : ℕ} {w : ℝ} (hw : 0 < w) (H M : ℕ) (hH : 2 * H + 1 ≤ q)
    (s1 s2 : ZMod q) :
    ∑ c ∈ (boxI M).filter (fun c => c ∈ resSet q M s1 s2), Qid w c ≤ rhoKey H w := by
  have hc : ∀ s : ZMod q, ((Finset.Icc (-(H : ℤ)) H).filter
      (fun u : ℤ => (u : ZMod q) = s)).card ≤ 1 := by
    intro s
    have h := res_count H hH (0 : ZMod q) {s}
    rw [Finset.card_singleton] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton, zero_add]
  have h := res_weight hw H M 1 1 (fun u : ℤ => (u : ZMod q) = s1)
    (fun u : ℤ => (u : ZMod q) = s2) (by convert hc s1) (by convert hc s2)
  unfold rhoKey
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [resSet, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h⟩⟩

theorem res_law {q : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] (out : Ω → ℤ × ℤ) {w ε : ℝ}
    (hw : 0 < w) (H M : ℕ) (hH : 2 * H + 1 ≤ q) (hT : ∀ ω, out ω ∈ boxI M)
    (hQ : ∀ c ∈ boxI M, 0 < Qid w c)
    (hx : ∑ c ∈ boxI M, law out c ^ 2 / Qid w c ≤ 1 + ε) (s1 s2 : ZMod q) :
    ((univ.filter fun ω => out ω ∈ resSet q M s1 s2).card : ℝ) / Fintype.card Ω
      ≤ Real.sqrt ((1 + ε) * rhoKey H w) :=
  law_set out (boxI M) (Qid w) hT hQ hx _ (rhoKey H w) (resSet_weight hw H M hH s1 s2)

theorem split_count {Ω Ja Jb : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype Ja]
    [Fintype Jb]
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (F : (Ja → Ω) → Jb → Finset Ω)
    (hρ : ∀ a j, ((F a j).card : ℝ) / Fintype.card Ω ≤ ρ) :
    ((univ.filter fun f : Ja ⊕ Jb → Ω =>
        ∀ j, f (Sum.inr j) ∈ F (fun i => f (Sum.inl i)) j).card : ℝ)
      ≤ (Fintype.card Ω : ℝ) ^ (Fintype.card Ja + Fintype.card Jb) * ρ ^ Fintype.card Jb := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ (Fintype.card Ja + Fintype.card Jb) := by positivity
  have hsplit := mu_split (κ := Ja) (J := Jb) (univ : Finset Ω)
    (fun _ => (Fintype.card Ω : ℝ)⁻¹) (fun _ _ => (inv_pos.mpr hΩ).le)
    (by simp [Finset.card_univ, hΩ.ne']) ρ hρ0 F (by
      intro a j
      have e : (univ : Finset Ω).filter (fun c => c ∈ F a j) = F a j := by
        ext ω
        simp
      rw [e, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      exact hρ a j)
  have hcard : (univ.filter fun f : Ja ⊕ Jb → Ω =>
        ∀ j, f (Sum.inr j) ∈ F (fun i => f (Sum.inl i)) j).card
      = ∑ a : Ja → Ω, ((univ : Finset (Jb → Ω)).filter (fun b => ∀ j, b j ∈ F a j)).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_bij'
      (fun (f : Ja ⊕ Jb → Ω) _ => (⟨fun i => f (Sum.inl i), fun j => f (Sum.inr j)⟩ :
        Σ _ : Ja → Ω, Jb → Ω))
      (fun (x : Σ _ : Ja → Ω, Jb → Ω) _ => Sum.elim x.1 x.2)
    · intro f hf
      simpa using hf
    · intro x hx
      simpa using hx
    · intro f _
      ext p
      cases p <;> rfl
    · intro x _
      rfl
  simp only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_mul, ← pow_add] at hsplit
  rw [← Nat.cast_sum, ← hcard, inv_pow] at hsplit
  rw [mul_inv_le_iff₀ hK] at hsplit
  linarith

theorem seed_count {q : ℕ} {S Ω Ja Jb ι : Type} [Fintype S] [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] [Fintype Ja] [Fintype Jb] (out : Ω → ℤ × ℤ) (M : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hT : ∀ ω, out ω ∈ boxI M)
    (hρ : ∀ s1 s2 : ZMod q,
      ((univ.filter fun ω => out ω ∈ resSet q M s1 s2).card : ℝ) / Fintype.card Ω ≤ ρ)
    (emb : S → (Ja ⊕ Jb → Ω)) (c : ℕ) (hemb : ∀ f, (univ.filter fun y => emb y = f).card ≤ c)
    (va : (Ja → ℤ × ℤ) → MV q ι) (E : (Jb → ℤ × ℤ) → MV q ι) (i1 i2 : Jb → ι)
    (hE1 : ∀ b j, E b (i1 j) = ((b j).1 : ZMod q))
    (hE2 : ∀ b j, E b (i2 j) = ((b j).2 : ZMod q)) (v : MV q ι) :
    ((univ.filter fun y : S => va (fun i => out (emb y (Sum.inl i)))
        + E (fun j => out (emb y (Sum.inr j))) = v).card : ℝ)
      ≤ c * ((Fintype.card Ω : ℝ) ^ (Fintype.card Ja + Fintype.card Jb)
        * ρ ^ Fintype.card Jb) := by
  let F : (Ja → Ω) → Jb → Finset Ω := fun a j => univ.filter (fun ω => out ω ∈ resSet q M
    (v (i1 j) - va (fun i => out (a i)) (i1 j)) (v (i2 j) - va (fun i => out (a i)) (i2 j)))
  have hA := split_count (Ja := Ja) (Jb := Jb) ρ hρ0 F (fun a j => hρ _ _)
  set Y := univ.filter fun y : S => va (fun i => out (emb y (Sum.inl i)))
        + E (fun j => out (emb y (Sum.inr j))) = v with hY
  have h1 : Y.image emb ⊆ univ.filter fun f : Ja ⊕ Jb → Ω =>
      ∀ j, f (Sum.inr j) ∈ F (fun i => f (Sum.inl i)) j := by
    intro f hf
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
    have hv : va (fun i => out (emb y (Sum.inl i)))
        + E (fun j => out (emb y (Sum.inr j))) = v := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have a1 := congrFun hv (i1 j)
    have a2 := congrFun hv (i2 j)
    simp only [MV.add_apply, hE1, hE2] at a1 a2
    simp only [F, resSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hT _, eq_sub_of_add_eq' a1, eq_sub_of_add_eq' a2⟩
  have h2 : Y.card ≤ c * (Y.image emb).card :=
    Finset.card_le_mul_card_image Y c fun b _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hemb b)
  have h3 : (Y.card : ℝ) ≤ c * ((Y.image emb).card : ℝ) := by exact_mod_cast h2
  have h4 : ((Y.image emb).card : ℝ) ≤ ((univ.filter fun f : Ja ⊕ Jb → Ω =>
      ∀ j, f (Sum.inr j) ∈ F (fun i => f (Sum.inl i)) j).card : ℝ) := by
    exact_mod_cast Finset.card_le_card h1
  exact h3.trans (mul_le_mul_of_nonneg_left (h4.trans hA) (Nat.cast_nonneg _))

/-- The bound of `hm_seed`: c·nΩ^nab·ρ^nb rounded down. -/
def mSeed (c nΩ nab nb : ℕ) (ρ : ℝ) : ℕ := ⌊(c : ℝ) * ((nΩ : ℝ) ^ nab * ρ ^ nb)⌋₊

/-- m of `hd_all`: the seeds whose tweak gives one key under one parent. -/
theorem hm_seed {q : ℕ} {R L S Rho Ω Ja Jb ι : Type} [CommRing R] [AddCommGroup L]
    [Module R L] [Module R (MV q ι)] [Fintype S] [Fintype Ω] [Nonempty Ω] [Fintype Ja]
    [Fintype Jb] [DecidableEq Ω] (A : L →ₗ[R] MV q ι) (sP : Rho → L) (eP : Rho → MV q ι) (g : S →
        Rho)
    (step : Rho → Rho → Rho) (hsP : ∀ a b, sP (step a b) = sP a + sP b)
    (heP : ∀ a b, eP (step a b) = eP a + eP b) (out : Ω → ℤ × ℤ) (M : ℕ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hT : ∀ ω, out ω ∈ boxI M)
    (hρ : ∀ s1 s2 : ZMod q,
      ((univ.filter fun ω => out ω ∈ resSet q M s1 s2).card : ℝ) / Fintype.card Ω ≤ ρ)
    (emb : S → (Ja ⊕ Jb → Ω)) (c : ℕ) (hemb : ∀ f, (univ.filter fun y => emb y = f).card ≤ c)
    (Rt : (Ja → ℤ × ℤ) → L) (Et : (Jb → ℤ × ℤ) → MV q ι) (i1 i2 : Jb → ι)
    (hE1 : ∀ b j, Et b (i1 j) = ((b j).1 : ZMod q))
    (hE2 : ∀ b j, Et b (i2 j) = ((b j).2 : ZMod q))
    (hgs : ∀ y, sP (g y) = Rt (fun i => out (emb y (Sum.inl i))))
    (hge : ∀ y, eP (g y) = Et (fun j => out (emb y (Sum.inr j))))
    (key : MV q ι) (par : Rho) (v : MV q ι) :
    (univ.filter fun y : S => pkU A sP eP key (step par (g y)) = v).card
      ≤ mSeed c (Fintype.card Ω) (Fintype.card Ja + Fintype.card Jb) (Fintype.card Jb) ρ := by
  apply Nat.le_floor
  have h := seed_count out M ρ hρ0 hT hρ emb c hemb (fun a => A (Rt a)) Et i1 i2 hE1 hE2
    (v - key - A (sP par) - eP par)
  refine le_trans (le_of_eq ?_) h
  congr 2
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pkU, hsP, heP, hgs, hge, map_add]
  constructor
  · intro h
    rw [← h]
    abel
  · intro h
    have h2 : v = A (Rt fun i => out (emb y (Sum.inl i))) + Et (fun j => out (emb y (Sum.inr j)))
        + key + A (sP par) + eP par := by
      rw [h]
      abel
    rw [h2]
    abel

/-- mk of `hd_all` when the node key gives a part cc of the seed. -/
theorem hmk_cc {S Rho Kx Cc X : Type} [Fintype S] (nk : X → Rho → Kx) (g : S → Rho)
    (step : Rho → Rho → Rho) (cc : S → Cc) (f : Kx → Cc)
    (hf : ∀ key par y, f (nk key (step par (g y))) = cc y) (mk : ℕ)
    (hcc : ∀ c, (univ.filter fun y => cc y = c).card ≤ mk) (key : X) (par : Rho) (v : Kx) :
    (univ.filter fun y : S => nk key (step par (g y)) = v).card ≤ mk := by
  refine (Finset.card_le_card ?_).trans (hcc (f v))
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  rw [← hf key par y, hy]

/-- One pair of the tweak with H = 2^27, for 2^12 − 1 ≤ w ≤ 2^12: the sampler's w is
σt² − 1/12. -/
theorem rhoKey_tpow2 {w : ℝ} (hlo : 2 ^ 12 - 1 ≤ w) (hhi : w ≤ 2 ^ 12) :
    Real.sqrt ((1 + (1 / 2 : ℝ) ^ 178) * rhoKey (2 ^ 27) w) ≤ 1 / 128 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hw : (0 : ℝ) < w := by linarith [show (1 : ℝ) < 2 ^ 12 by norm_num]
  have hpi := Real.pi_gt_three
  have he : Real.exp (-((2 ^ 27 : ℕ) : ℝ) ^ 2 / (2 * w)) ≤ 1 / 2 ^ 41 := by
    have e1 : -((2 ^ 27 : ℕ) : ℝ) ^ 2 / (2 * w) ≤ -2 ^ 41 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    refine (Real.exp_le_exp.mpr e1).trans ?_
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by norm_num)
    have := Real.add_one_le_exp ((2 : ℝ) ^ 41)
    linarith
  have h1 : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (2 * Real.pi * w) ≤ 1 / (2 * 3 * (2 ^ 12 - 1)) := by
    rw [Nat.cast_one, one_mul]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have h2 : 4 * Real.exp (-((2 ^ 27 : ℕ) : ℝ) ^ 2 / (2 * w)) / Real.pi
      ≤ 4 * (1 / 2 ^ 41) / 3 := by
    apply div_le_div₀ (by norm_num) (by linarith) (by norm_num) hpi.le
  have h3 : rhoKey (2 ^ 27) w ≤ 1 / 20000 := by
    unfold rhoKey
    refine (add_le_add h1 h2).trans ?_
    norm_num
  have h4 : (1 / 2 : ℝ) ^ 178 ≤ 1 / 100 := by norm_num
  have h5 := rhoKey_nonneg (2 ^ 27) hw
  calc (1 + (1 / 2 : ℝ) ^ 178) * rhoKey (2 ^ 27) w
      ≤ (1 + 1 / 100) * (1 / 20000) := mul_le_mul (by linarith) h3 h5 (by norm_num)
    _ ≤ (1 / 128) ^ 2 := by norm_num

end

#print axioms hm_seed
#print axioms res_law
#print axioms hmk_cc
#print axioms rhoKey_tpow2
