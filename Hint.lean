/-
Two pieces toward the Hint-MLWE step, and the forking bound solved for acc.

`baseSg_hint`: with t = A s + e, a signature of the base signer on coins (r, e₂) and challenge
c is a function of the key and the hint (c, c·s + r, c·e + e₂), with commitment
round(A z − c·t + y). So the signer of the programmed game needs the secret only through those
hints, which is the sample Hint-MLWE gives. The game after that step, in which t is replaced
by a uniform key and the hints are kept, is not built here: its commitment
round(A z − c·u + y) depends on the challenge, and `progSys` takes the commitment as a
function of the coins alone.

`fork_prob`: the count of `fork_count` as fractions, solved for acc:
  acc ≤ q/|C| + √(q·ext)
-/
import Inst

open Finset Classical

section hint
variable {R L M W Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- A signature from the key and a hint (c, z, y), with no secret. -/
def hintSg (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (t : M) (c : R) (z : L) (y : M) :
    R × L × W :=
  (c, z, rnd (A z - c • t + y) - rnd (A z - (p * c) • rt t))

theorem baseSg_hint (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (t : M) (s : L) (e : M) (hkey : t = A s + e) (r : L) (e₂ : M) (x : Ch) :
    baseSg ch A p rt rnd t s (r, e₂) x
      = hintSg A p rt rnd t (ch x) (ch x • s + r) (ch x • e + e₂) := by
  have hw : A (ch x • s + r) - ch x • t + (ch x • e + e₂) = A r + e₂ := by
    rw [hkey, map_add, map_smul, smul_add]
    abel
  simp only [baseSg, hintSg, hw]

end hint

theorem fork_solve (a e b : ℝ) (he : 0 ≤ e) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ e + b * a) : a ≤ b + Real.sqrt e := by
  by_contra hlt
  push Not at hlt
  have hs0 : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
  have hs : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he
  have h1 : 0 < a - b - Real.sqrt e := by linarith
  have h2 : 0 < a := by linarith
  have h3 : 0 ≤ a - Real.sqrt e := by linarith
  nlinarith [mul_pos h1 h2, mul_nonneg hs0 h3]

/-- From the count W²·c ≤ q·X·(F + W) to fractions: acc = W/X and ext = F/(X·c). -/
theorem fork_prob (W X F c q : ℕ) (hX : 0 < X) (hc : 0 < c)
    (h : W ^ 2 * c ≤ q * (X * (F + W))) :
    (W : ℝ) / X ≤ q / c + Real.sqrt (q * (F / (X * c))) := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hr : (W : ℝ) ^ 2 * c ≤ q * (X * (F + W)) := by exact_mod_cast h
  refine fork_solve _ _ _ (by positivity) (by positivity) ?_
  have e1 : (q : ℝ) * (F / (X * c)) + q / c * (W / X) = q * (X * (F + W)) / (X ^ 2 * c) := by
    field_simp
  rw [div_pow, e1, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (X : ℝ))]

section prob
variable {C R L M W Msg Ω Qx : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [Inhabited C] [Fintype Ω] [Fintype C] [DecidableEq Ω]
  [DecidableEq C] [Nonempty Ω] {q : ℕ}

/-- `fork_count` as fractions: the chance a run wins is at most q/|C| + √(q·ext), with ext the
chance over a run and one redrawn answer that the extractor's output is an MSIS solution. -/
theorem fork_count_prob (e : Ω → M × Msg × W → Qx)
    (he : ∀ ω x y, e ω x = e ω y → x.2.2 = y.2.2)
    (a : Ω → HA Qx C (Msg × W × L × M)) (t : Ω → M) (ch : C → R)
    (hch : Function.Injective ch) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (hrep : ∀ ω, (a ω).noRep) :
    ((univ.filter fun x : Ω × (Fin q → C) =>
        ∃ i : Fin q, winsAt e a t ch A up Nm B i x).card : ℝ)
        / Fintype.card (Ω × (Fin q → C))
      ≤ q / Fintype.card C
        + Real.sqrt (q * (((univ.filter fun y : (Ω × (Fin q → C)) × C => ∃ i : Fin q,
            winsAt e a t ch A up Nm B i y.1 ∧
            forkSol a t ch A Nm B i y.1 (y.1.1, Function.update y.1.2 i y.2)).card : ℝ)
          / (Fintype.card (Ω × (Fin q → C)) * Fintype.card C))) :=
  fork_prob _ _ _ _ _ Fintype.card_pos Fintype.card_pos
    (fork_count e he a t ch hch A up Nm B hrep)

end prob

#print axioms baseSg_hint
#print axioms fork_count_prob
