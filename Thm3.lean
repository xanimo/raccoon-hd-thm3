/-
The repair of theorem 3 of eprint 2026/380, for one fixed base oracle and fixed coins.

Covers: the simulated signature equals the rerandomized signer's on the same coins,
the map from the adversary's hash queries to base queries is injective, the converted
forgery is fresh and verifies under the base key with a larger bound.
Does not cover: probability. That the adversary's view is the real one outside the
bad events, and the chance of those events, are argued in theorem3-repair.md.

The scheme enters through hypotheses, which Round.lean proves per coefficient for the
rounding of the reference code: `hrnd` is `round_diff` with `centred_min` and `l2_lift`,
`hth` and `hthρ` with their δ are `round_back`, and `N` is a seminorm by `centred_add`.
Concrete.lean and Poly.lean build `M` and `W` as (Z_q[x]/(x^N+1))^k and discharge them.

`L` holds s and z, `M` holds t, e and A·z, `W` holds commitments and hints.
`p` is 2^νt, `rt` rounds t and `rnd` rounds a commitment. The key is (A, t) with A fixed,
so a key is written as its t.
-/
import Mathlib

variable {R L M W Msg Rho : Type*} [CommRing R] [AddCommGroup L] [Module R L]

section algebra
variable [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- Sign of figure 9 with coins r and e₂. -/
def sign (H : M × Msg × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (t : M) (s : L) (μ : Msg) (r : L) (e₂ : M) : R × L × W :=
  let w := rnd (A r + e₂)
  let c := H (t, μ, w)
  let z := c • s + r
  (c, z, w - rnd (A z - (p * c) • rt t))

/-- The commitment a verifier recomputes. -/
def commit (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (t : M) (σ : R × L × W) : W :=
  rnd (A σ.2.1 - (p * σ.1) • rt t) + σ.2.2

/-- A signature under t turned into one under t' by shifting z by a•s': same challenge, same commitment. -/
def conv (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (t t' : M) (s' : L)
    (σ : R × L × W) : R × L × W :=
  (σ.1, σ.2.1 + σ.1 • s',
    commit A p rt rnd t σ - rnd (A (σ.2.1 + σ.1 • s') - (p * σ.1) • rt t'))

theorem commit_conv (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (t t' : M) (s' : L)
    (σ : R × L × W) :
    commit A p rt rnd t' (conv A p rt rnd t t' s' σ) = commit A p rt rnd t σ := by
  simp [commit, conv]

/-- The signing oracle's answer for ⟨μ, ρ⟩, converted, is Sign(sk_ρ, μ) on the same coins
under an oracle that sends (vk_ρ, μ, w) to (vk, ⟨μ, ρ⟩, w). -/
theorem sign_sim (H HA : M × Msg × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (t tρ : M) (s s' : L) (μ μρ : Msg) (r : L) (e₂ : M)
    (hHA : ∀ w, HA (tρ, μ, w) = H (t, μρ, w)) :
    sign HA A p rt rnd tρ (s + s') μ r e₂
      = conv A p rt rnd t tρ s' (sign H A p rt rnd t s μρ r e₂) := by
  have hz : ∀ c : R, c • (s + s') + r = c • s + r + c • s' := by
    intro c; rw [smul_add]; abel
  simp only [sign, conv, commit, hHA, hz]
  simp

/-- X − X' = c·(δ_ρ − δ − e'). -/
theorem diff_identity (A : L →ₗ[R] M) (p c : R) (t tρ th thρ δ δρ e' : M) (s' z z' : L)
    (htρ : tρ = t + A s' + e') (hth : p • th = t - δ) (hthρ : p • thρ = tρ - δρ)
    (hz : z' = z - c • s') :
    (A z - (p * c) • thρ) - (A z' - (p * c) • th) = c • (δρ - δ - e') := by
  rw [mul_comm p c, mul_smul, mul_smul, hth, hthρ, hz, htρ, map_sub, map_smul]
  simp only [smul_sub, smul_add]
  abel

end algebra

section queries

/-- Where a hash query of the adversary goes: a key that is the base key or a rerandomized
one goes to the base key with the tweak in the message. -/
def redirect (lookup : M → Option Rho) (enc : Msg → Rho → Msg) (t : M) (q : M × Msg × W) :
    M × Msg × W :=
  match lookup q.1 with
  | some ρ => (t, enc q.2.1 ρ, q.2.2)
  | none => q

/-- With no two tweaks on one key and the base key among them, no two queries meet. -/
theorem redirect_injective (lookup : M → Option Rho) (enc : Msg → Rho → Msg) (t : M)
    (pk : Rho → M) (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (hpk : ∀ v ρ, lookup v = some ρ → pk ρ = v) (ht : lookup t ≠ none) :
    Function.Injective (redirect (W := W) lookup enc t) := by
  rintro ⟨v, m, w⟩ ⟨v', m', w'⟩ h
  unfold redirect at h
  cases hv : lookup v with
  | some ρ =>
    cases hv' : lookup v' with
    | some ρ' =>
      simp only [hv, hv', Prod.mk.injEq] at h
      obtain ⟨hm, hρ⟩ := henc _ _ _ _ h.2.1
      have : v = v' := by rw [← hpk v ρ hv, ← hpk v' ρ' hv', hρ]
      simp [this, hm, h.2.2]
    | none =>
      simp only [hv, hv', Prod.mk.injEq] at h
      exact absurd (h.1 ▸ hv') ht
  | none =>
    cases hv' : lookup v' with
    | some ρ' =>
      simp only [hv, hv', Prod.mk.injEq] at h
      exact absurd (h.1.symm ▸ hv) ht
    | none =>
      simpa [hv, hv'] using h

/-- A query at a key the lookup knows goes to the base key with the tweak in the message. -/
theorem redirect_apply {C : Type*} (lookup : M → Option Rho) (enc : Msg → Rho → Msg) (t : M)
    (H : M × Msg × W → C) (v : M) (ρ : Rho) (hv : lookup v = some ρ) (m : Msg) (w : W) :
    (H ∘ redirect lookup enc t) (v, m, w) = H (t, enc m ρ, w) := by
  simp [redirect, hv]

/-- The message of the converted forgery was not asked of the base signing oracle. -/
theorem fresh (enc : Msg → Rho → Msg)
    (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (asked : Set Msg) (μ : Msg) (ρ : Rho) (hμ : μ ∉ asked) :
    enc μ ρ ∉ {x | ∃ m ∈ asked, ∃ ρ', x = enc m ρ'} := by
  rintro ⟨m, hm, ρ', h⟩
  exact hμ ((henc _ _ _ _ h).1 ▸ hm)

end queries

section forgery
variable [SeminormedAddCommGroup M] [Module R M] [AddCommGroup W]

/-- Verify of figure 9 with bound B. `N` is the norm of (z, 2^νw·h). -/
def verify (H : M × Msg × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (N : AddGroupSeminorm (L × W)) (B : ℝ) (t : M) (μ : Msg) (σ : R × L × W) : Prop :=
  σ.1 = H (t, μ, commit A p rt rnd t σ) ∧ N (σ.2.1, σ.2.2) ≤ B

/-- Verify as a chain would run it: from the rounded key `th` and an identifier `kid` of the
full key, such as its hash, with no access to the full key. -/
def verifyK {K : Type*} (H' : K × Msg × W → R) (A : L →ₗ[R] M) (p : R) (rnd : M → W)
    (N : AddGroupSeminorm (L × W)) (B : ℝ) (kid : K) (th : M) (μ : Msg) (σ : R × L × W) : Prop :=
  σ.1 = H' (kid, μ, rnd (A σ.2.1 - (p * σ.1) • th) + σ.2.2) ∧ N (σ.2.1, σ.2.2) ≤ B

/-- It is `verify` with the hash keyed by the identifier, so every statement about `verify`
for an arbitrary hash covers it. What it adds is that two keys in play must not share an
identifier, which `redirect_injective` asks of the lookup. -/
theorem verifyK_iff {K : Type*} (H' : K × Msg × W → R) (κ : M → K) (A : L →ₗ[R] M) (p : R)
    (rt : M → M) (rnd : M → W) (N : AddGroupSeminorm (L × W)) (B : ℝ) (t : M) (μ : Msg)
    (σ : R × L × W) :
    verifyK H' A p rnd N B (κ t) (rt t) μ σ
      ↔ verify (fun x => H' (κ x.1, x.2)) A p rt rnd N B t μ σ := Iff.rfl

/-- A forgery under the rerandomized key, converted, verifies under the base key for ⟨μ, ρ⟩
with the bound raised by ‖c·s'‖ + ‖c·e'‖ + ‖c·(δ_ρ − δ)‖ + κ.
`κ` is what a difference of two roundings adds, and `hN` says the norm of a pair is at most
the sum of the norms of its halves. -/
theorem forgery_transfers (H HA : M × Msg × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (N : AddGroupSeminorm (L × W)) (nL : L → ℝ) (B κ : ℝ)
    (hNL : ∀ x : L, N (x, 0) ≤ nL x)
    (hrnd : ∀ a b : M, N (0, rnd a - rnd b) ≤ ‖a - b‖ + κ)
    (t tρ δ δρ e' : M) (s' : L) (μ μρ : Msg) (σ : R × L × W)
    (htρ : tρ = t + A s' + e') (hth : p • rt t = t - δ) (hthρ : p • rt tρ = tρ - δρ)
    (hHA : ∀ w, HA (tρ, μ, w) = H (t, μρ, w))
    (hv : verify HA A p rt rnd N B tρ μ σ) :
    verify H A p rt rnd N (B + nL (σ.1 • s') + ‖σ.1 • e'‖ + ‖σ.1 • (δρ - δ)‖ + κ) t μρ
      (conv A p rt rnd tρ t (-s') σ) := by
  obtain ⟨c, z, h⟩ := σ
  obtain ⟨hc, hB⟩ := hv
  refine ⟨?_, ?_⟩
  · rw [commit_conv, ← hHA]; exact hc
  · simp only [conv, commit] at hB ⊢
    have hd := diff_identity A p c t tρ (rt t) (rt tρ) δ δρ e' s' z (z + c • -s')
      htρ hth hthρ (by rw [smul_neg]; abel)
    set X := A z - (p * c) • rt tρ
    set X' := A (z + c • -s') - (p * c) • rt t
    have hsplit : (z + c • -s', rnd X + h - rnd X')
        = (z, h) + (-(c • s'), (0 : W)) + ((0 : L), rnd X - rnd X') := by
      ext
      · simp [smul_neg]
      · simp; abel
    have h1 : N (-(c • s'), (0 : W)) ≤ nL (c • s') := by
      have : (-(c • s'), (0 : W)) = -(c • s', (0 : W)) := by simp
      rw [this, map_neg_eq_map]; exact hNL _
    have h2 : N ((0 : L), rnd X - rnd X') ≤ ‖c • e'‖ + ‖c • (δρ - δ)‖ + κ := by
      refine (hrnd X X').trans ?_
      rw [hd]
      have : c • (δρ - δ - e') = c • (δρ - δ) - c • e' := by rw [smul_sub]
      rw [this]
      have := norm_sub_le (c • (δρ - δ)) (c • e')
      linarith
    rw [hsplit]
    calc N ((z, h) + (-(c • s'), (0 : W)) + ((0 : L), rnd X - rnd X'))
        ≤ N ((z, h) + (-(c • s'), (0 : W))) + N ((0 : L), rnd X - rnd X') :=
          map_add_le_add N _ _
      _ ≤ N (z, h) + N (-(c • s'), (0 : W)) + N ((0 : L), rnd X - rnd X') := by
          gcongr; exact map_add_le_add N _ _
      _ ≤ _ := by linarith

end forgery

section residual
variable [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The check the reduction to SelfTargetMSIS needs of a forgery: the challenge is the hash
of the commitment w, and A·z − c·t is within B of w scaled back, with no rounding of t and
no hint. `N` is the norm of the pair. -/
def rverify (H : M × Msg × W → R) (A : L →ₗ[R] M) (up : W → M) (N : AddGroupSeminorm (L × M))
    (B : ℝ) (t : M) (μ : Msg) (σ : R × L × W) : Prop :=
  σ.1 = H (t, μ, σ.2.2) ∧ N (σ.2.1, up σ.2.2 - (A σ.2.1 - σ.1 • t)) ≤ B

end residual

/-- `sign_sim` for the redirected oracle: what `Game.ident` asks of the two signers. -/
theorem sign_sim_redirect [AddCommGroup M] [Module R M] [AddCommGroup W]
    (lookup : M → Option Rho) (enc : Msg → Rho → Msg)
    (H : M × Msg × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (t tρ : M) (s s' : L) (μ : Msg) (ρ : Rho) (r : L) (e₂ : M) (hv : lookup tρ = some ρ) :
    sign (H ∘ redirect lookup enc t) A p rt rnd tρ (s + s') μ r e₂
      = conv A p rt rnd t tρ s' (sign H A p rt rnd t s (enc μ ρ) r e₂) :=
  sign_sim H _ A p rt rnd t tρ s s' μ (enc μ ρ) r e₂
    (fun w => redirect_apply lookup enc t H tρ ρ hv μ w)

#print axioms sign_sim
#print axioms redirect_injective
#print axioms forgery_transfers
