/-
Coefficient vectors over Z_q with the centred ℓ2 norm and the rounding of the reference code.
-/
import Thm3
import Round

open Finset

/-- ℓ2 triangle inequality for coordinates bounded by a sum. -/
theorem l2_tri {ι : Type*} [Fintype ι] (f g h : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hle : ∀ i, f i ≤ g i + h i) :
    Real.sqrt (∑ i, f i ^ 2) ≤ Real.sqrt (∑ i, g i ^ 2) + Real.sqrt (∑ i, h i ^ 2) := by
  have h1 : Real.sqrt (∑ i, f i ^ 2) ≤ Real.sqrt (∑ i, (g i + h i) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hf i) (hle i) 2)
  refine h1.trans ?_
  have := norm_add_le (WithLp.toLp 2 g : EuclideanSpace ℝ ι) (WithLp.toLp 2 h)
  simpa [EuclideanSpace.norm_eq, sq_abs] using this

/-- The centred absolute value of a residue. -/
noncomputable def cabs {m : ℕ} (x : ZMod m) : ℝ := (x.valMinAbs.natAbs : ℝ)

theorem cabs_nonneg {m : ℕ} (x : ZMod m) : 0 ≤ cabs x := Nat.cast_nonneg _

theorem cabs_zero {m : ℕ} [NeZero m] : cabs (0 : ZMod m) = 0 := by simp [cabs]

theorem cabs_neg {m : ℕ} [NeZero m] (x : ZMod m) : cabs (-x) = cabs x := by
  simp [cabs, ZMod.natAbs_valMinAbs_neg]

attribute [simp] cabs_zero cabs_neg

theorem cabs_add {m : ℕ} [NeZero m] (x y : ZMod m) : cabs (x + y) ≤ cabs x + cabs y := by
  unfold cabs
  exact_mod_cast (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

/-- `poly_rshift` on one coefficient: (x + mid) / P mod (q / P). -/
def rnd1 (q P mid : ℕ) (x : ZMod q) : ZMod (q / P) := (((x.val + mid) / P : ℕ) : ZMod (q / P))

/-- A residue as its representative and its centred value. -/
theorem val_sub_val {q : ℕ} [NeZero q] (a b : ZMod q) :
    ∃ j : ℤ, (a.val : ℤ) - b.val = (a - b).valMinAbs + j * q := by
  have h : (((a.val : ℤ) - b.val : ℤ) : ZMod q) = (((a - b).valMinAbs : ℤ) : ZMod q) := by
    simp
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  exact ⟨-j, by linarith [hj]⟩

/-- `round_diff` for residues: P times the centred difference of two roundings is within 2P
of the centred difference. -/
theorem rnd1_diff (q P mid : ℕ) [NeZero q] [NeZero (q / P)] (hP : 0 < P) (a b : ZMod q) :
    (P : ℝ) * cabs (rnd1 q P mid a - rnd1 q P mid b) ≤ cabs (a - b) + 2 * P := by
  obtain ⟨j, hj⟩ := val_sub_val a b
  have hd : 2 * |(a - b).valMinAbs| ≤ (q : ℤ) := by
    have := ZMod.natAbs_valMinAbs_le (a - b)
    rw [Int.abs_eq_natAbs]; omega
  obtain ⟨y, hy, hyb⟩ := round_diff P q mid a.val b.val (a - b).valMinAbs j (by exact_mod_cast hP)
    (by positivity) (by exact_mod_cast a.val_lt) (by positivity) (by exact_mod_cast b.val_lt) hj hd
  have hc : (((q : ℤ) / (P : ℤ) : ℤ) : ZMod (q / P)) = 0 := by
    have : ((q : ℤ) / (P : ℤ)) = ((q / P : ℕ) : ℤ) := by norm_cast
    rw [this]; exact_mod_cast ZMod.natCast_self (q / P)
  have e1 : ∀ x : ZMod q, rnd1 q P mid x = ((((x.val : ℤ) + mid) / P : ℤ) : ZMod (q / P)) := by
    intro x
    have : (((x.val : ℤ) + mid) / P : ℤ) = (((x.val + mid) / P : ℕ) : ℤ) := by norm_cast
    rw [this, Int.cast_natCast]; rfl
  have he : rnd1 q P mid a - rnd1 q P mid b = ((y : ℤ) : ZMod (q / P)) := by
    rw [e1, e1, ← Int.cast_sub, hy, Int.cast_add, Int.cast_mul, hc]; simp
  have hmin : (rnd1 q P mid a - rnd1 q P mid b).valMinAbs.natAbs ≤ y.natAbs :=
    ZMod.natAbs_min_of_le_div_two (q / P) _ y (by rw [ZMod.coe_valMinAbs, he])
      (ZMod.natAbs_valMinAbs_le _)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hyb
  have hyb' : (P : ℝ) * (y.natAbs : ℝ) ≤ ((a - b).valMinAbs.natAbs : ℝ) + 2 * P := by
    exact_mod_cast hyb
  have h1 : cabs (rnd1 q P mid a - rnd1 q P mid b) ≤ (y.natAbs : ℝ) := by
    unfold cabs; exact_mod_cast hmin
  calc (P : ℝ) * cabs (rnd1 q P mid a - rnd1 q P mid b) ≤ P * (y.natAbs : ℝ) := by gcongr
    _ ≤ _ := hyb'


/-- `round_back` for residues: 2^ν times the rounded coefficient is the coefficient up to 3P/2. -/
theorem rnd1_back (q P mid : ℕ) [NeZero q] [NeZero (q / P)] (hP : 0 < P) (hmid : 2 * mid = P)
    (hq : 2 * P ≤ q) (t : ZMod q) :
    ∃ δ : ZMod q, (P : ZMod q) * ((rnd1 q P mid t).val : ZMod q) = t - δ ∧ 2 * cabs δ ≤ 3 * P := by
  obtain ⟨δ, k, h, hb⟩ := round_back P q mid t.val (by exact_mod_cast hP) (by exact_mod_cast hmid)
    (by exact_mod_cast hq) (by positivity) (by exact_mod_cast t.val_lt)
  refine ⟨(δ : ZMod q), ?_, ?_⟩
  · have hv : ((rnd1 q P mid t).val : ℤ) = ((t.val : ℤ) + mid) / P % ((q : ℤ) / P) := by
      rw [rnd1, ZMod.val_natCast]; norm_cast
    have h' := congrArg (fun z : ℤ => (z : ZMod q)) h
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero, ZMod.natCast_zmod_val] at h'
    rw [← hv] at h'
    simp only [Int.cast_natCast] at h'
    rw [← h']; ring
  · have hmin : ((δ : ZMod q)).valMinAbs.natAbs ≤ δ.natAbs :=
      ZMod.natAbs_min_of_le_div_two q _ δ (by rw [ZMod.coe_valMinAbs]) (ZMod.natAbs_valMinAbs_le _)
    rw [Int.abs_eq_natAbs] at hb
    have hb' : 2 * (δ.natAbs : ℝ) ≤ 3 * P := by exact_mod_cast hb
    have : cabs (δ : ZMod q) ≤ (δ.natAbs : ℝ) := by unfold cabs; exact_mod_cast hmin
    linarith

/-- `round_back_tight` for residues. -/
theorem rnd1_back_tight (q P mid : ℕ) [NeZero q] [NeZero (q / P)] (hP : 0 < P)
    (hmid : 2 * mid = P) (hq : 2 * P ≤ q) (t : ZMod q) :
    ∃ δ : ZMod q, (P : ZMod q) * ((rnd1 q P mid t).val : ZMod q) = t - δ
      ∧ cabs δ ≤ mid + (q % P : ℕ) := by
  obtain ⟨δ, k, h, hb⟩ := round_back_tight P q mid t.val (by exact_mod_cast hP)
    (by exact_mod_cast hmid) (by exact_mod_cast hq) (by positivity) (by exact_mod_cast t.val_lt)
  refine ⟨(δ : ZMod q), ?_, ?_⟩
  · have hv : ((rnd1 q P mid t).val : ℤ) = ((t.val : ℤ) + mid) / P % ((q : ℤ) / P) := by
      rw [rnd1, ZMod.val_natCast]; norm_cast
    have h' := congrArg (fun z : ℤ => (z : ZMod q)) h
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero, ZMod.natCast_zmod_val] at h'
    rw [← hv] at h'
    simp only [Int.cast_natCast] at h'
    rw [← h']; ring
  · have hmin : ((δ : ZMod q)).valMinAbs.natAbs ≤ δ.natAbs :=
      ZMod.natAbs_min_of_le_div_two q _ δ (by rw [ZMod.coe_valMinAbs]) (ZMod.natAbs_valMinAbs_le _)
    rw [Int.abs_eq_natAbs] at hb
    have hb' : (δ.natAbs : ℝ) ≤ mid + (q % P : ℕ) := by exact_mod_cast hb
    have : cabs (δ : ZMod q) ≤ (δ.natAbs : ℝ) := by unfold cabs; exact_mod_cast hmin
    linarith

/-- `up_round` for residues: the commitment a verifier rebuilds, scaled back, is what was
rounded plus g, with g at most P times the centred hint plus P/2 + 2·(q mod P). -/
theorem up_rnd1 (q P mid : ℕ) [NeZero q] [NeZero (q / P)] (hP : 0 < P) (hmid : 2 * mid = P)
    (hq : 2 * P ≤ q) (x : ZMod q) (h : ZMod (q / P)) :
    ∃ g : ZMod q, (P : ZMod q) * ((rnd1 q P mid x + h).val : ZMod q) = x + g
      ∧ cabs g ≤ P * cabs h + mid + 2 * (q % P : ℕ) := by
  have hdef := ZMod.valMinAbs_def_pos h
  obtain ⟨e, he0, he1, hhc⟩ : ∃ e : ℤ, 0 ≤ e ∧ e ≤ 1 ∧
      (h.val : ℤ) = h.valMinAbs + e * ((q : ℤ) / P) := by
    have hc : ((q : ℤ) / (P : ℤ)) = ((q / P : ℕ) : ℤ) := by norm_cast
    by_cases hle : h.val ≤ (q / P) / 2
    · exact ⟨0, le_rfl, by norm_num, by rw [hdef, if_pos hle]; ring⟩
    · exact ⟨1, by norm_num, le_rfl, by rw [hdef, if_neg hle, hc]; ring⟩
  obtain ⟨r, k, hr, hb⟩ := up_round P q mid x.val h.val h.valMinAbs e (by exact_mod_cast hP)
    (by exact_mod_cast hmid) (by exact_mod_cast hq) (by positivity) (by exact_mod_cast x.val_lt)
    (by positivity) (by exact_mod_cast h.val_lt) hhc he0 he1
  refine ⟨(r : ZMod q), ?_, ?_⟩
  · have hv : ((rnd1 q P mid x + h).val : ℤ)
        = (((x.val : ℤ) + mid) / P % ((q : ℤ) / P) + h.val) % ((q : ℤ) / P) := by
      rw [ZMod.val_add, rnd1, ZMod.val_natCast]; norm_cast
    have h' := congrArg (fun z : ℤ => (z : ZMod q)) hr
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero, ZMod.natCast_zmod_val] at h'
    rw [← hv] at h'
    simp only [Int.cast_natCast] at h'
    rw [← h']; ring
  · have hmin : ((r : ZMod q)).valMinAbs.natAbs ≤ r.natAbs :=
      ZMod.natAbs_min_of_le_div_two q _ r (by rw [ZMod.coe_valMinAbs]) (ZMod.natAbs_valMinAbs_le _)
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hb
    have hb' : (r.natAbs : ℝ) ≤ P * (h.valMinAbs.natAbs : ℝ) + mid + 2 * (q % P : ℕ) := by
      exact_mod_cast hb
    have : cabs (r : ZMod q) ≤ (r.natAbs : ℝ) := by unfold cabs; exact_mod_cast hmin
    unfold cabs at *
    linarith

section vectors
variable {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [NeZero q]

/-- Coefficient vectors mod q, with the centred ℓ2 norm. -/
def MV (q : ℕ) (ι : Type*) := ι → ZMod q

instance : AddCommGroup (MV q ι) := inferInstanceAs (AddCommGroup (ι → ZMod q))

omit [Fintype ι] [NeZero q] in
@[simp] theorem MV.zero_apply (i : ι) : (0 : MV q ι) i = 0 := rfl
omit [Fintype ι] [NeZero q] in
@[simp] theorem MV.neg_apply (a : MV q ι) (i : ι) : (-a) i = -(a i) := rfl
omit [Fintype ι] [NeZero q] in
@[simp] theorem MV.add_apply (a b : MV q ι) (i : ι) : (a + b) i = a i + b i := rfl
omit [Fintype ι] [NeZero q] in
@[simp] theorem MV.sub_apply (a b : MV q ι) (i : ι) : (a - b) i = a i - b i := rfl

/-- The centred ℓ2 norm. -/
noncomputable def nrmSemi : AddGroupSeminorm (MV q ι) where
  toFun v := Real.sqrt (∑ i, cabs (v i) ^ 2)
  map_zero' := by
    have : ∀ i : ι, cabs ((0 : MV q ι) i) = 0 := fun i => cabs_zero
    simp [this]
  add_le' a b := l2_tri _ _ _ (fun i => cabs_nonneg _) (fun i => cabs_add (a i) (b i))
  neg' a := by
    have : ∀ i : ι, cabs ((-a) i) = cabs (a i) := fun i => cabs_neg (a i)
    simp [this]

noncomputable instance : SeminormedAddCommGroup (MV q ι) :=
  AddGroupSeminorm.toSeminormedAddCommGroup nrmSemi

theorem norm_MV (v : MV q ι) : ‖v‖ = Real.sqrt (∑ i, cabs (v i) ^ 2) := rfl

/-- Coefficients each at most K give a norm of at most K·√n. -/
theorem norm_le_of_coeff (v : MV q ι) (K : ℝ) (hK : 0 ≤ K) (h : ∀ i, cabs (v i) ≤ K) :
    ‖v‖ ≤ K * Real.sqrt (Fintype.card ι) := by
  rw [norm_MV]
  have : ∑ i : ι, cabs (v i) ^ 2 ≤ Fintype.card ι * K ^ 2 := by
    calc ∑ i : ι, cabs (v i) ^ 2 ≤ ∑ _i : ι, K ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (cabs_nonneg _) (h i) 2
      _ = Fintype.card ι * K ^ 2 := by simp
  calc Real.sqrt (∑ i, cabs (v i) ^ 2) ≤ Real.sqrt (Fintype.card ι * K ^ 2) := Real.sqrt_le_sqrt this
    _ = K * Real.sqrt (Fintype.card ι) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hK, mul_comm]

variable {q' : ℕ} [NeZero q']

/-- The norm of (z, P·h): z centred mod q and h centred mod q'. -/
noncomputable def pairSemi (P : ℝ) (hP : 0 ≤ P) : AddGroupSeminorm (MV q κ × MV q' ι) where
  toFun x := Real.sqrt (∑ i : κ ⊕ ι,
    (Sum.elim (fun i => cabs (x.1 i)) (fun i => P * cabs (x.2 i)) i) ^ 2)
  map_zero' := by
    have h1 : ∀ i : κ, cabs ((0 : MV q κ) i) = 0 := fun i => cabs_zero
    simp [h1, cabs_zero]
  add_le' a b := by
    refine l2_tri _ _ _ ?_ ?_
    · rintro (i | i)
      · exact cabs_nonneg _
      · exact mul_nonneg hP (cabs_nonneg _)
    · rintro (i | i)
      · exact cabs_add (a.1 i) (b.1 i)
      · simp only [Sum.elim_inr, Prod.snd_add, Pi.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (cabs_add _ _) hP
  neg' a := by
    have h1 : ∀ i : κ, cabs ((-a.1) i) = cabs (a.1 i) := fun i => cabs_neg (a.1 i)
    simp [h1, cabs_neg]

theorem pairSemi_apply (P : ℝ) (hP : 0 ≤ P) (x : MV q κ × MV q' ι) :
    pairSemi P hP x = Real.sqrt (∑ i : κ, cabs (x.1 i) ^ 2 + ∑ i : ι, (P * cabs (x.2 i)) ^ 2) := by
  change Real.sqrt _ = _
  simp

theorem pairSemi_left (P : ℝ) (hP : 0 ≤ P) (x : MV q κ) :
    pairSemi (ι := ι) (q' := q') P hP (x, 0) = ‖x‖ := by
  rw [pairSemi_apply, norm_MV]
  simp [cabs_zero]

theorem pairSemi_right (P : ℝ) (hP : 0 ≤ P) (h : MV q' ι) :
    pairSemi (q := q) (κ := κ) P hP (0, h) = Real.sqrt (∑ i, (P * cabs (h i)) ^ 2) := by
  have h1 : ∀ i : κ, cabs ((0 : MV q κ) i) = 0 := fun i => cabs_zero
  rw [pairSemi_apply]
  simp [h1]

end vectors

section assembled
variable {q Pt Pw midt midw : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [NeZero q] [NeZero (q / Pt)] [NeZero (q / Pw)]
variable {R Msg : Type*} [CommRing R] [Module R (MV q κ)] [Module R (MV q ι)]

/-- A bound that verifies still verifies when raised. -/
theorem verify_mono {L M W : Type*} [AddCommGroup L] [Module R L] [SeminormedAddCommGroup M]
    [Module R M] [AddCommGroup W] (H : M × Msg × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (N : AddGroupSeminorm (L × W)) (B B' : ℝ) (hB : B ≤ B') (t : M) (μ : Msg)
    (σ : R × L × W) (h : verify H A p rt rnd N B t μ σ) : verify H A p rt rnd N B' t μ σ :=
  ⟨h.1, h.2.trans hB⟩

/-- Rounding of a key and of a commitment, as the reference code does them. -/
def rtV (q Pt midt : ℕ) (t : MV q ι) : MV q ι := fun i => ((rnd1 q Pt midt (t i)).val : ZMod q)
def rndV (q Pw midw : ℕ) (a : MV q ι) : MV (q / Pw) ι := fun i => rnd1 q Pw midw (a i)

/-- The hint moves by at most 2^(νw+1)·√n more than what was rounded. -/
theorem rndV_diff (hPw : 0 < Pw) (a b : MV q ι) :
    pairSemi (q := q) (κ := κ) (Pw : ℝ) (Nat.cast_nonneg _) (0, rndV q Pw midw a - rndV q Pw midw b)
      ≤ ‖a - b‖ + 2 * Pw * Real.sqrt (Fintype.card ι) := by
  rw [pairSemi_right, norm_MV]
  have h := l2_tri (fun i : ι => (Pw : ℝ) * cabs (rndV q Pw midw a i - rndV q Pw midw b i))
    (fun i => cabs (a i - b i)) (fun _ => 2 * (Pw : ℝ))
    (fun i => mul_nonneg (Nat.cast_nonneg _) (cabs_nonneg _))
    (fun i => rnd1_diff q Pw midw hPw (a i) (b i))
  have hc : Real.sqrt (∑ _i : ι, (2 * (Pw : ℝ)) ^ 2) = 2 * Pw * Real.sqrt (Fintype.card ι) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity), mul_comm]
  rw [hc] at h
  exact h

/-- Theorem 3's conversion for coefficient vectors mod q with the reference rounding.
`hp` says p is 2^νt on coefficients, and `hcL`, `hcM` that the challenge lengthens a vector
by at most τ. Both hold in Z_q[x]/(x^N+1) and are not proved here. -/
theorem concrete_forgery (H HA : MV q ι × Msg × MV (q / Pw) ι → R)
    (A : MV q κ →ₗ[R] MV q ι) (p : R) (τ B : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q) (hPw : 0 < Pw)
    (hp : ∀ v : MV q ι, p • v = fun i => (Pt : ZMod q) * v i)
    (t tρ e' : MV q ι) (s' : MV q κ) (μ μρ : Msg) (σ : R × MV q κ × MV (q / Pw) ι)
    (hτ : 0 ≤ τ) (hcL : ∀ x : MV q κ, ‖σ.1 • x‖ ≤ τ * ‖x‖) (hcM : ∀ x : MV q ι, ‖σ.1 • x‖ ≤ τ * ‖x‖)
    (htρ : tρ = t + A s' + e')
    (hHA : ∀ w, HA (tρ, μ, w) = H (t, μρ, w))
    (hv : verify HA A p (rtV q Pt midt) (rndV q Pw midw)
      (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B tρ μ σ) :
    verify H A p (rtV q Pt midt) (rndV q Pw midw) (pairSemi (Pw : ℝ) (Nat.cast_nonneg _))
      (B + τ * ‖s'‖ + τ * ‖e'‖ + (3 * τ * Pt + 2 * Pw) * Real.sqrt (Fintype.card ι)) t μρ
      (conv A p (rtV q Pt midt) (rndV q Pw midw) tρ t (-s') σ) := by
  have hex : ∃ δf : MV q ι → MV q ι, (∀ v i, (Pt : ZMod q) * ((rnd1 q Pt midt (v i)).val : ZMod q)
      = v i - δf v i) ∧ ∀ v i, 2 * cabs (δf v i) ≤ 3 * Pt := by
    choose δ0 h0 h0b using fun (v : MV q ι) (i : ι) => rnd1_back q Pt midt hPt hmidt hqt (v i)
    exact ⟨δ0, h0, h0b⟩
  obtain ⟨δf, hδ, hδb⟩ := hex
  have hth : ∀ v : MV q ι, p • rtV q Pt midt v = v - δf v := by
    intro v; rw [hp]; funext i; exact hδ v i
  have hδn : ‖δf tρ - δf t‖ ≤ 3 * Pt * Real.sqrt (Fintype.card ι) := by
    refine norm_le_of_coeff _ _ (by positivity) fun i => ?_
    have h1 := cabs_add (δf tρ i) (-(δf t i))
    rw [cabs_neg] at h1
    have h2 := hδb tρ i
    have h3 := hδb t i
    have : (δf tρ - δf t) i = δf tρ i + -(δf t i) := by
      change δf tρ i - δf t i = _; ring
    rw [this]; linarith
  have key := forgery_transfers H HA A p (rtV q Pt midt) (rndV q Pw midw)
    (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) (fun x => ‖x‖) B (2 * Pw * Real.sqrt (Fintype.card ι))
    (fun x => (pairSemi_left _ _ x).le) (fun a b => rndV_diff hPw a b)
    t tρ (δf t) (δf tρ) e' s' μ μρ σ htρ (hth t) (hth tρ) hHA hv
  refine verify_mono H A p _ _ _ _ _ ?_ t μρ _ key
  have h1 := hcL s'
  have h2 := hcM e'
  have h3 := (hcM (δf tρ - δf t)).trans (mul_le_mul_of_nonneg_left hδn hτ)
  nlinarith [h1, h2, h3]

/-- A commitment scaled back by 2^νw. -/
def upV (q Pw : ℕ) (w : MV (q / Pw) ι) : MV q ι := fun i => (Pw : ZMod q) * ((w i).val : ZMod q)

/-- A forgery under the rerandomized key gives the short vector for the base key directly:
z' = z − c·s' and the residual of the commitment, within
B + τ‖s'‖ + τ‖e'‖ + (τ·(2^(νt−1) + q mod 2^νt) + 2^(νw−1) + 2·(q mod 2^νw))·√n.
The rounding is paid once. -/
theorem concrete_residual (H HA : MV q ι × Msg × MV (q / Pw) ι → R)
    (A : MV q κ →ₗ[R] MV q ι) (p : R) (τ B : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (hp : ∀ v : MV q ι, p • v = fun i => (Pt : ZMod q) * v i)
    (t tρ e' : MV q ι) (s' : MV q κ) (μ μρ : Msg) (σ : R × MV q κ × MV (q / Pw) ι)
    (hτ : 0 ≤ τ) (hcL : ∀ x : MV q κ, ‖σ.1 • x‖ ≤ τ * ‖x‖) (hcM : ∀ x : MV q ι, ‖σ.1 • x‖ ≤ τ * ‖x‖)
    (htρ : tρ = t + A s' + e')
    (hHA : ∀ w, HA (tρ, μ, w) = H (t, μρ, w))
    (hv : verify HA A p (rtV q Pt midt) (rndV q Pw midw)
      (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B tρ μ σ) :
    rverify H A (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one)
      (B + τ * ‖s'‖ + τ * ‖e'‖
        + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (Fintype.card ι))
      t μρ (σ.1, σ.2.1 - σ.1 • s', commit A p (rtV q Pt midt) (rndV q Pw midw) tρ σ) := by
  obtain ⟨c, z, h⟩ := σ
  obtain ⟨hc, hB⟩ := hv
  refine ⟨by rw [← hHA]; exact hc, ?_⟩
  -- the rounded key
  have hex : ∃ δρ : MV q ι, (∀ i, (Pt : ZMod q) * ((rnd1 q Pt midt (tρ i)).val : ZMod q)
      = tρ i - δρ i) ∧ ∀ i, cabs (δρ i) ≤ midt + (q % Pt : ℕ) := by
    choose δ0 h0 h0b using fun (i : ι) => rnd1_back_tight q Pt midt hPt hmidt hqt (tρ i)
    exact ⟨δ0, h0, h0b⟩
  obtain ⟨δρ, hδ, hδb⟩ := hex
  have hth : p • rtV q Pt midt tρ = tρ - δρ := by rw [hp]; funext i; exact hδ i
  -- the rebuilt commitment
  set X : MV q ι := A z - (p * c) • rtV q Pt midt tρ with hX
  have hex2 : ∃ g : MV q ι, (∀ i, (Pw : ZMod q) * ((rnd1 q Pw midw (X i) + h i).val : ZMod q)
      = X i + g i) ∧ ∀ i, cabs (g i) ≤ Pw * cabs (h i) + midw + 2 * (q % Pw : ℕ) := by
    choose g0 h0 h0b using fun (i : ι) => up_rnd1 q Pw midw hPw hmidw hqw (X i) (h i)
    exact ⟨g0, h0, h0b⟩
  obtain ⟨g, hg, hgb⟩ := hex2
  have hup : upV q Pw (commit A p (rtV q Pt midt) (rndV q Pw midw) tρ (c, z, h)) = X + g := by
    funext i; exact hg i
  have hXe : X = A z - c • t - c • A s' - c • e' + c • δρ := by
    rw [hX, mul_comm p c, mul_smul, hth, htρ]
    simp only [smul_sub, smul_add]; abel
  have hres : upV q Pw (commit A p (rtV q Pt midt) (rndV q Pw midw) tρ (c, z, h))
      - (A (z - c • s') - c • t) = g - c • e' + c • δρ := by
    rw [hup, hXe, map_sub, map_smul]; abel
  change pairSemi (q' := q) (1 : ℝ) zero_le_one (z - c • s', _) ≤ _
  rw [hres]
  have hsplit : (z - c • s', g - c • e' + c • δρ)
      = (z, g) + (-(c • s'), (0 : MV q ι)) + ((0 : MV q κ), -(c • e')) + ((0 : MV q κ), c • δρ) := by
    ext
    · simp [sub_eq_add_neg]
    · simp [sub_eq_add_neg]
  have hN0 : ∀ y : MV q ι, pairSemi (q := q) (κ := κ) (q' := q) (1 : ℝ) zero_le_one (0, y) = ‖y‖ := by
    intro y; rw [pairSemi_right, norm_MV]; simp
  have h1 : pairSemi (q' := q) (1 : ℝ) zero_le_one (-(c • s'), (0 : MV q ι)) = ‖c • s'‖ := by
    have : (-(c • s'), (0 : MV q ι)) = -(c • s', (0 : MV q ι)) := by simp
    rw [this, map_neg_eq_map]; exact pairSemi_left (ι := ι) (q' := q) _ _ _
  have h2 : pairSemi (q := q) (κ := κ) (q' := q) (1 : ℝ) zero_le_one (0, -(c • e')) = ‖c • e'‖ := by
    rw [hN0, norm_neg]
  have h3 := hN0 (c • δρ)
  have hδn : ‖δρ‖ ≤ (midt + (q % Pt : ℕ)) * Real.sqrt (Fintype.card ι) :=
    norm_le_of_coeff _ _ (by positivity) hδb
  -- (z, g) against (z, 2^νw·h)
  have hzg : pairSemi (q' := q) (1 : ℝ) zero_le_one (z, g)
      ≤ pairSemi (Pw : ℝ) (Nat.cast_nonneg _) (z, h)
        + (midw + 2 * (q % Pw : ℕ)) * Real.sqrt (Fintype.card ι) := by
    rw [pairSemi_apply, pairSemi_apply]
    have := l2_tri (ι := κ ⊕ ι)
      (Sum.elim (fun i => cabs (z i)) (fun i => cabs (g i)))
      (Sum.elim (fun i => cabs (z i)) (fun i => (Pw : ℝ) * cabs (h i)))
      (Sum.elim (fun _ => 0) (fun _ => (midw : ℝ) + 2 * (q % Pw : ℕ)))
      (by rintro (i | i) <;> exact cabs_nonneg _)
      (by
        rintro (i | i)
        · simp
        · have := hgb i; simp only [Sum.elim_inr]; linarith)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
    have hk : Real.sqrt (∑ _x : κ, (0 : ℝ) ^ 2 + ∑ _x : ι, ((midw : ℝ) + 2 * (q % Pw : ℕ)) ^ 2)
        = (midw + 2 * (q % Pw : ℕ)) * Real.sqrt (Fintype.card ι) := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity), mul_comm]
    rw [hk] at this
    simpa using this
  rw [hsplit]
  have t1 := map_add_le_add (pairSemi (q' := q) (1 : ℝ) zero_le_one)
    ((z, g) + (-(c • s'), (0 : MV q ι)) + ((0 : MV q κ), -(c • e'))) ((0 : MV q κ), c • δρ)
  have t2 := map_add_le_add (pairSemi (q' := q) (1 : ℝ) zero_le_one)
    ((z, g) + (-(c • s'), (0 : MV q ι))) ((0 : MV q κ), -(c • e'))
  have t3 := map_add_le_add (pairSemi (q' := q) (1 : ℝ) zero_le_one)
    (z, g) (-(c • s'), (0 : MV q ι))
  have b1 := hcL s'
  have b2 := hcM e'
  have b3 := (hcM δρ).trans (mul_le_mul_of_nonneg_left hδn hτ)
  have hB' : pairSemi (Pw : ℝ) (Nat.cast_nonneg _) (z, h) ≤ B := hB
  rw [h1] at t3
  rw [h2] at t2
  rw [h3] at t1
  nlinarith [t1, t2, t3, b1, b2, b3, hzg, hB']

end assembled

#print axioms concrete_residual

#print axioms concrete_forgery
