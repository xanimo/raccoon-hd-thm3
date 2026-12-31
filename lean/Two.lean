/-
Two accepted responses on one commitment, without rewinding.

`msis`: a nonzero (z, u, c) with A·z + u − c·t = 0 and (z, u) within the bound, which is an MSIS
solution for [A | I | −t].
`two_sol`, `two_msis`: two SelfTargetMSIS solutions with one commitment that differ anywhere give
one, whether or not their challenges differ. `fork_msis` is the case c ≠ c' (`fork_msis_msis`).
`two_rverify`: the same for two signatures that pass `rverify` with one commitment, under any two
oracles and messages.
`hintEv_two`: the same for the hint-form event of two runs with one commitment, at the base key,
on the vectors `fzT` rewrites. `fzT_ne`: under one handle, two forgeries that differ in (c, z)
have different rewritten vectors, so `hintEv_two_handle` asks only that.
-/
import St
import Msis

section two
variable {R L M W Msg : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M]

/-- An MSIS solution for [A | I | −t]: a nonzero vector of the kernel with (z, u) short. -/
def msis (A : L →ₗ[R] M) (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (t : M) (z : L) (u : M)
    (c : R) : Prop :=
  A z + u - c • t = 0 ∧ (z, u, c) ≠ 0 ∧ Nm (z, u) ≤ B

theorem two_sol (A : L →ₗ[R] M) (Nm : AddGroupSeminorm (L × M)) (B₁ B₂ : ℝ) (t : M)
    (c c' : R) (z z' : L) (u u' v : M) (he : A z + u - c • t = v)
    (he' : A z' + u' - c' • t = v) (hn : Nm (z, u) ≤ B₁) (hn' : Nm (z', u') ≤ B₂)
    (hd : (z, u, c) ≠ (z', u', c')) :
    msis A Nm (B₁ + B₂) t (z - z') (u - u') (c - c') := by
  refine ⟨?_, ?_, ?_⟩
  · have : A (z - z') + (u - u') - (c - c') • t = (A z + u - c • t) - (A z' + u' - c' • t) := by
      rw [map_sub, sub_smul]; abel
    rw [this, he, he', sub_self]
  · intro h0
    rw [Prod.mk_eq_zero, Prod.mk_eq_zero] at h0
    exact hd (by rw [sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2.1, sub_eq_zero.mp h0.2.2])
  · have e : ((z - z', u - u') : L × M) = (z, u) - (z', u') := rfl
    rw [e]
    calc Nm ((z, u) - (z', u')) ≤ Nm (z, u) + Nm (z', u') := map_sub_le_add Nm _ _
      _ ≤ B₁ + B₂ := add_le_add hn hn'

/-- Two SelfTargetMSIS solutions with one commitment that differ anywhere give an MSIS
solution within the sum of the bounds. The oracles and the messages need not agree. -/
theorem two_msis (H H' : M × Msg × W → R) (A : L →ₗ[R] M) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (B₁ B₂ : ℝ) (t : M) (μ μ' : Msg) (c c' : R) (z z' : L)
    (u u' : M) (w : W) (h : stmsis H A up Nm B₁ t μ c z u w)
    (h' : stmsis H' A up Nm B₂ t μ' c' z' u' w) (hd : (z, u, c) ≠ (z', u', c')) :
    msis A Nm (B₁ + B₂) t (z - z') (u - u') (c - c') :=
  two_sol A Nm B₁ B₂ t c c' z z' u u' (up w) h.2.1 h'.2.1 h.2.2 h'.2.2 hd

/-- `fork_msis` is the case of different challenges. -/
theorem fork_msis_msis (H H' : M × Msg × W → R) (A : L →ₗ[R] M) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (B₁ B₂ : ℝ) (t : M) (μ μ' : Msg) (c c' : R) (z z' : L)
    (u u' : M) (w : W) (h : stmsis H A up Nm B₁ t μ c z u w)
    (h' : stmsis H' A up Nm B₂ t μ' c' z' u' w) (hc : c ≠ c') :
    msis A Nm (B₁ + B₂) t (z - z') (u - u') (c - c') :=
  two_msis H H' A up Nm B₁ B₂ t μ μ' c c' z z' u u' w h h'
    (fun e => hc (Prod.mk.inj (Prod.mk.inj e).2).2)

/-- Two different signatures that pass `rverify` with one commitment give an MSIS solution. -/
theorem two_rverify (H H' : M × Msg × W → R) (A : L →ₗ[R] M) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (B₁ B₂ : ℝ) (t : M) (μ μ' : Msg) (c c' : R) (z z' : L)
    (w : W) (h : rverify H A up Nm B₁ t μ (c, z, w)) (h' : rverify H' A up Nm B₂ t μ' (c', z', w))
    (hd : (c, z) ≠ (c', z')) :
    msis A Nm (B₁ + B₂) t (z - z')
      ((up w - (A z - c • t)) - (up w - (A z' - c' • t))) (c - c') := by
  have s := (rverify_iff_stmsis H A up Nm B₁ t μ (c, z, w)).mp h
  have s' := (rverify_iff_stmsis H' A up Nm B₂ t μ' (c', z', w)).mp h'
  refine two_msis H H' A up Nm B₁ B₂ t μ μ' c c' z z' _ _ w s s' ?_
  intro e
  exact hd (by rw [(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).2])

end two

section runs
variable {R L M W Msg MsgB Rho Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The hint-form event of two runs with one commitment, under any two oracles, gives an MSIS
solution for [A | I | −t] at the base key within twice the bound, when the rewritten vectors
or the challenges differ. -/
theorem hintEv_two (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (t : M)
    (pk : Rho → M) (s' : Rho → L) (N : ℕ) (H H' : (M × MsgB) × (W ⊕ Fin N) → Ch)
    (r r' : (((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB)
      × (ℕ → W))
    (h : hintEv ch A p rt rnd up Nm Br enc t pk s' N H r)
    (h' : hintEv ch A p rt rnd up Nm Br enc t pk s' N H' r')
    (hw : fwT A p rt rnd pk r = fwT A p rt rnd pk r')
    (hd : ((fzT A p rt rnd up t pk s' r).1, (fzT A p rt rnd up t pk s' r).2, r.1.1.1.2.2.1)
      ≠ ((fzT A p rt rnd up t pk s' r').1, (fzT A p rt rnd up t pk s' r').2, r'.1.1.1.2.2.1)) :
    msis A Nm (Br + Br) t
      ((fzT A p rt rnd up t pk s' r).1 - (fzT A p rt rnd up t pk s' r').1)
      ((fzT A p rt rnd up t pk s' r).2 - (fzT A p rt rnd up t pk s' r').2)
      (r.1.1.1.2.2.1 - r'.1.1.1.2.2.1) := by
  obtain ⟨_, _, hn⟩ := h
  obtain ⟨_, _, hn'⟩ := h'
  exact two_sol A Nm Br Br t _ _ _ _ _ _ (up (fwT A p rt rnd pk r))
    (fzT_sol A p rt rnd up t pk s' r)
    ((fzT_sol A p rt rnd up t pk s' r').trans (by rw [hw])) hn hn' hd

/-- Under one handle, forgeries that differ in (c, z) have different rewritten vectors. -/
theorem fzT_ne (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M) (t : M)
    (pk : Rho → M) (s' : Rho → L)
    (r r' : (((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB)
      × (ℕ → W))
    (hρ : r.1.1.1.2.1 = r'.1.1.1.2.1)
    (hd : (r.1.1.1.2.2.1, r.1.1.1.2.2.2.1) ≠ (r'.1.1.1.2.2.1, r'.1.1.1.2.2.2.1)) :
    ((fzT A p rt rnd up t pk s' r).1, (fzT A p rt rnd up t pk s' r).2, r.1.1.1.2.2.1)
      ≠ ((fzT A p rt rnd up t pk s' r').1, (fzT A p rt rnd up t pk s' r').2,
        r'.1.1.1.2.2.1) := by
  intro e
  apply hd
  have ec : r.1.1.1.2.2.1 = r'.1.1.1.2.2.1 := (Prod.mk.inj (Prod.mk.inj e).2).2
  have ez : r.1.1.1.2.2.2.1 - r.1.1.1.2.2.1 • s' r.1.1.1.2.1
      = r'.1.1.1.2.2.2.1 - r'.1.1.1.2.2.1 • s' r'.1.1.1.2.1 := (Prod.mk.inj e).1
  rw [← hρ, ← ec] at ez
  exact Prod.ext ec (sub_left_injective ez)

/-- `hintEv_two` for two forgeries under one handle with one commitment that differ in
(c, z). -/
theorem hintEv_two_handle (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (t : M)
    (pk : Rho → M) (s' : Rho → L) (N : ℕ) (H H' : (M × MsgB) × (W ⊕ Fin N) → Ch)
    (r r' : (((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB)
      × (ℕ → W))
    (h : hintEv ch A p rt rnd up Nm Br enc t pk s' N H r)
    (h' : hintEv ch A p rt rnd up Nm Br enc t pk s' N H' r')
    (hw : fwT A p rt rnd pk r = fwT A p rt rnd pk r')
    (hρ : r.1.1.1.2.1 = r'.1.1.1.2.1)
    (hd : (r.1.1.1.2.2.1, r.1.1.1.2.2.2.1) ≠ (r'.1.1.1.2.2.1, r'.1.1.1.2.2.2.1)) :
    msis A Nm (Br + Br) t
      ((fzT A p rt rnd up t pk s' r).1 - (fzT A p rt rnd up t pk s' r').1)
      ((fzT A p rt rnd up t pk s' r).2 - (fzT A p rt rnd up t pk s' r').2)
      (r.1.1.1.2.2.1 - r'.1.1.1.2.2.1) :=
  hintEv_two ch A p rt rnd up Nm Br enc t pk s' N H H' r r' h h' hw
    (fzT_ne A p rt rnd up t pk s' r r' hρ hd)

end runs

#print axioms two_msis
#print axioms two_rverify
#print axioms hintEv_two_handle
