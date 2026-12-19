/-
The reduction's win in Z_q[x]/(x^N+1): a forgery that verifies in the reduction's transcript
of `Joined`, under a key an issued tweak gives, yields z' and a residual for the base key
under the base oracle on ⟨μ, ρ⟩, within the bound of `raccoon_residual`.
-/
import Poly
import Bad

open Polynomial Classical

variable {q N k : ℕ} [NeZero q] [NeZero N]

theorem raccoon_win_residual {ℓ Pt Pw midt midw : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
    {Msg Rho ι Ch : Type} (ch : Ch → (ZMod q)[X])
    (H : MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → (ZMod q)[X])
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Rho → Msg) (t : MV q (Fin k × Fin N)) (sk : MV q (Fin ℓ × Fin N)) (ρ0 : Rho)
    (pk : Rho → MV q (Fin k × Fin N)) (s' : Rho → MV q (Fin ℓ × Fin N))
    (e' : Rho → MV q (Fin k × Fin N)) (ρs : ℕ → Rho)
    (cs : ℕ → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (n : ℕ)
    (hd : distinctKeys pk t ρ0 ρs n) (hkey : ∀ ρ, pk ρ = t + A (s' ρ) + e' ρ)
    (μ : Msg) (ρ : Rho)
    (σ : (ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))
    (s : Finset ι) (u : ι → (ZMod q)[X])
    (hu : ∀ i ∈ s, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) (hc : σ.1 = ∑ i ∈ s, u i)
    (hiss : (schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc t sk ρ0 pk s'
      ρs cs).issued n ρ)
    (hv : verify (H ∘ (schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc t sk
        ρ0 pk s' ρs cs).φ n) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
      (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk ρ) μ σ) :
    rverify H A (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one)
      (B + s.card * ‖s' ρ‖ + s.card * ‖e' ρ‖
        + (s.card * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
      t (enc μ ρ) (σ.1, σ.2.1 - σ.1 • s' ρ,
        commit A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (pk ρ) σ) := by
  obtain ⟨i, hi, rfl⟩ := hiss
  exact raccoon_residual H _ A B hPt hmidt hqt hPw hmidw hqw t (pk (ρs i)) (e' (ρs i))
    (s' (ρs i)) μ (enc μ (ρs i)) σ s u hu hc (hkey _)
    (fun w => redirect_apply (lookupN pk t ρ0 ρs n) enc t H (pk (ρs i)) (ρs i)
      (lookupN_issued pk t ρ0 ρs n hd i hi) μ w) hv

theorem rverify_mono {R L M W Msg : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup W] {H : M × Msg × W → R} {A : L →ₗ[R] M}
    {up : W → M} {Nm : AddGroupSeminorm (L × M)} {B B' : ℝ} {t : M} {μ : Msg} {σ : R × L × W}
    (h : rverify H A up Nm B t μ σ) (hB : B ≤ B') : rverify H A up Nm B' t μ σ :=
  ⟨h.1, h.2.trans hB⟩

section reduction
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg Rho Ch Ω' : Type} [Fintype Rho] [Fintype Ω'] [Fintype Msg] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]

/-- The reduction of the repaired theorem 3 in Z_q[x]/(x^N+1), counted over the oracle, the
keys and coins ω', and n uniform tweaks. The adversary outputs (μ, ρ, σ) and wins the real
game if ρ was issued, μ was not signed and σ verifies under the key ρ gives. Whenever it wins
outside a q_h·n/|Rho| fraction of runs, the reduction holds (μ, ρ, σ') with ⟨μ, ρ⟩ not asked of
the base signer and σ' a short vector for the base key and base oracle:
  A·z' + u − c·t = 2^νw·w  with ‖(z', u)‖ within the bound of `raccoon_residual`.
Challenges are sums of τ signed monomials, and bs, be bound the tweaks' secrets and errors. -/
theorem raccoon_reduction (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Rho → Msg) (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (ρ0 : Rho) (t : Ω' → MV q (Fin k × Fin N)) (sk : Ω' → MV q (Fin ℓ × Fin N))
    (pk : Ω' → Rho → MV q (Fin k × Fin N)) (s' : Ω' → Rho → MV q (Fin ℓ × Fin N))
    (e' : Ω' → Rho → MV q (Fin k × Fin N))
    (cs : Ω' → ℕ → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (n qh : ℕ)
    (a : Adv (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N)) Ch Rho
      ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pk ω ρ0 = t ω) (hpk : ∀ ω, Function.Injective (pk ω))
    (hkey : ∀ ω ρ, pk ω ρ = t ω + A (s' ω ρ) + e' ω ρ)
    (hbs : ∀ ω ρ, ‖s' ω ρ‖ ≤ bs) (hbe : ∀ ω ρ, ‖e' ω ρ‖ ≤ be)
    (hfit : a.fits n) (hq : a.asks qh) :
    realWins (fun ω : Ω' × (Fin n → Rho) => schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt)
        (rndV q Pw midw) enc (t ω.1) (sk ω.1) ρ0 (pk ω.1) (s' ω.1) (str ρ0 n ω.2) (cs ω.1)) a
        (fun G ω o => (∃ i, i < n ∧ str ρ0 n ω.2 i = o.1.2.1) ∧ o.1.1 ∉ o.2.2 ∧
          verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk ω.1 o.1.2.1) o.1.1 o.1.2.2)
        * (Fintype.card Rho * Fintype.card (Fin n → Rho))
      ≤ countRuns (fun p : (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → Ch)
            × (Ω' × (Fin n → Rho)) =>
          ∃ μ ρ σ', (∀ m ∈ (runSim (schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt)
                (rndV q Pw midw) enc (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1)
                (str ρ0 n p.2.2) (cs p.2.1)) p.1 a 0 0 []).2.2, ∀ ρ', enc μ ρ ≠ enc m ρ') ∧
            rverify (ch ∘ p.1) A (upV q Pw) (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              (B + τ * bs + τ * be
                + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              (t p.2.1) (enc μ ρ) σ')
          * (Fintype.card Rho * Fintype.card (Fin n → Rho))
        + qh * n * Fintype.card Rho ^ n
          * allRuns (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N)) Ch
              (Ω' × (Fin n → Rho)) := by
  refine (scheme_real_le ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc ρ0 t sk pk
    s' cs n qh a _ henc hpk0 hpk hfit hq).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (simWins_le _ n a _ _ ?_)) _)
  rintro ⟨H, ω⟩ ⟨hiss, hfr, hv⟩
  obtain ⟨u, hu, hc⟩ := hch _
  have hd : distinctKeys (pk ω.1) (t ω.1) ρ0 (str ρ0 n ω.2) n :=
    ⟨fun i _ j _ e => hpk ω.1 e, fun i _ e => hpk ω.1 (e.trans (hpk0 ω.1).symm)⟩
  have hr := raccoon_win_residual ch (ch ∘ H) A B hPt hmidt hqt hPw hmidw hqw enc (t ω.1)
    (sk ω.1) ρ0 (pk ω.1) (s' ω.1) (e' ω.1) (str ρ0 n ω.2) (cs ω.1) n hd (hkey ω.1) _ _ _
    Finset.univ u (fun i _ => hu i) (hv.1.trans hc) hiss hv
  refine ⟨_, _, _, ?_, rverify_mono hr ?_⟩
  · intro m hm ρ' he
    exact hfr ((henc _ _ _ _ he).1 ▸ hm)
  · rw [Finset.card_univ, Fintype.card_fin]
    gcongr
    · exact hbs _ _
    · exact hbe _ _

end reduction

#print axioms raccoon_win_residual
#print axioms raccoon_reduction
