/-
The programmed game in the terms of the forking count.

`prog_acc` is `acc_bridge` for the algorithm `toHA` makes of an adversary and the programmed
signer. A forgery's hash point is its (key, message) with the commitment sent through the
exchange of `Prog.lean` (`eW`), and `bW` is the algorithm that asks that point before it stops,
asks no point twice and outputs the candidate. `short_acc` is that for `shortEv`: the runs of
the programmed game that end in the short vector are, as a fraction, at most the runs of `bW`
that win at a query, to which `fork_count` applies.
-/
import Bridge
import Final

open Finset Classical

set_option linter.unusedSectionVars false

variable {R L M W Msg Rho Ω Ch Sg Coin Out : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- Where (key, message, commitment) is hashed in the programmed game. -/
noncomputable def eW (Wf : Ω → Coin → W) (cs : Ω → ℕ → Coin) (N : ℕ) :
    Ω → M × Msg × W → (M × Msg) × (W ⊕ Fin N) :=
  fun ω x => ((x.1, x.2.1), swp (fun i => Wf ω (cs ω i)) N N (.inl x.2.2))

theorem eW_inj (Wf : Ω → Coin → W) (cs : Ω → ℕ → Coin) (N : ℕ) (ω : Ω) (x y : M × Msg × W)
    (h : eW Wf cs N ω x = eW Wf cs N ω y) : x.2.2 = y.2.2 := by
  unfold eW at h
  have h2 := (swp_involutive (fun i => Wf ω (cs ω i)) N N).injective (Prod.mk.inj h).2
  exact Sum.inl.inj h2

/-- The adversary with the programmed signer, asking the candidate's point before it stops. -/
noncomputable def bW (t : Ω → M) (Wf : Ω → Coin → W) (sg : Ω → Coin → Ch → Sg) (N : ℕ)
    (cs : Ω → ℕ → Coin) (adv : Ω → SA (M × Msg) W Ch Sg Msg Out)
    (sol : Ω → Out × ℕ × List Msg → Msg × W × L × M) :
    Ω → HA ((M × Msg) × (W ⊕ Fin N)) Ch (Msg × W × L × M) :=
  fun ω => (((toHA (fun μ => (t ω, μ)) (Wf ω) (sg ω) N (cs ω) (adv ω) 0 []).final
    fun o => eW Wf cs N ω (t ω, (sol ω o).1, (sol ω o).2.1)).memo fun _ => none).map
      fun oc => sol ω oc.1

theorem bW_noRep (t : Ω → M) (Wf : Ω → Coin → W) (sg : Ω → Coin → Ch → Sg) (N : ℕ)
    (cs : Ω → ℕ → Coin) (adv : Ω → SA (M × Msg) W Ch Sg Msg Out)
    (sol : Ω → Out × ℕ × List Msg → Msg × W × L × M) (ω : Ω) :
    (bW t Wf sg N cs adv sol ω).noRep :=
  HA.map_noRep _ _ (HA.memo_noRep _ _)

section counting
variable [Fintype Ω] [Fintype Ch] [Fintype M] [Fintype Msg] [Fintype W] [Inhabited Ch]

theorem prog_acc (t : Ω → M) (Wf : Ω → Coin → W) (sg : Ω → Coin → Ch → Sg) (N q : ℕ)
    (cs : Ω → ℕ → Coin) (adv : Ω → SA (M × Msg) W Ch Sg Msg Out)
    (hq : ∀ ω, (adv ω).asks q) (hfit : ∀ ω, (adv ω).fits N)
    (ch : Ch → R) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M)) (B : ℝ)
    (sol : Ω → Out × ℕ × List Msg → Msg × W × L × M) (cR : Ω → Out × ℕ × List Msg → R)
    (hsol : ∀ ω o, A (sol ω o).2.2.1 + (sol ω o).2.2.2 - cR ω o • t ω = up (sol ω o).2.1) :
    (univ.filter fun p : ((M × Msg) × (W ⊕ Fin N) → Ch) × Ω =>
        cR p.2 (runSimP (progSys (fun μ => (t p.2, μ)) (Wf p.2) (sg p.2) N (cs p.2)) p.1
            ((adv p.2).lift N) 0 0 [])
          = ch (p.1 (eW Wf cs N p.2 (t p.2,
              (sol p.2 (runSimP (progSys (fun μ => (t p.2, μ)) (Wf p.2) (sg p.2) N (cs p.2)) p.1
                ((adv p.2).lift N) 0 0 [])).1,
              (sol p.2 (runSimP (progSys (fun μ => (t p.2, μ)) (Wf p.2) (sg p.2) N (cs p.2)) p.1
                ((adv p.2).lift N) 0 0 [])).2.1))) ∧
        Nm ((sol p.2 (runSimP (progSys (fun μ => (t p.2, μ)) (Wf p.2) (sg p.2) N (cs p.2)) p.1
              ((adv p.2).lift N) 0 0 [])).2.2.1,
            (sol p.2 (runSimP (progSys (fun μ => (t p.2, μ)) (Wf p.2) (sg p.2) N (cs p.2)) p.1
              ((adv p.2).lift N) 0 0 [])).2.2.2) ≤ B).card
        * Fintype.card Ch ^ (q + N + 1)
      ≤ (univ.filter fun x : Ω × (Fin (q + N + 1) → Ch) => ∃ i : Fin (q + N + 1),
          winsAt (eW Wf cs N) (bW t Wf sg N cs adv sol) t ch A up Nm B i x).card
        * Fintype.card Ch ^ Fintype.card ((M × Msg) × (W ⊕ Fin N)) := by
  have h := acc_bridge (fun ω => toHA (fun μ => (t ω, μ)) (Wf ω) (sg ω) N (cs ω) (adv ω) 0 [])
    (q + N) (fun ω => toHA_fitsQ _ _ _ _ _ _ q N 0 [] (hq ω) (hfit ω)) (eW Wf cs N) t ch A up
    Nm B sol cR hsol
  simp only [toHA_run] at h
  convert h
  rfl

/-- The candidate the reduction's converted forgery gives. -/
def solOf {Mg : Type} (A : L →ₗ[R] M) (pr : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (enc : Mg → Option M → Msg) (t : M) (pk : Rho → M) (s' : Rho → L)
    (o : (Mg × Rho × (R × L × W)) × List Rho × List (Mg × Rho)) : Msg × W × L × M :=
  (enc o.1.1 (some (pk o.1.2.1)), commit A pr rt rnd (pk o.1.2.1) o.1.2.2,
    o.1.2.2.2.1 - o.1.2.2.1 • s' o.1.2.1,
    up (commit A pr rt rnd (pk o.1.2.1) o.1.2.2)
      - (A (o.1.2.2.2.1 - o.1.2.2.1 • s' o.1.2.1) - o.1.2.2.1 • t))

theorem short_acc {Mg : Type} (ch : Ch → R) (A : L →ₗ[R] M) (pr : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (enc : Mg → Option M → Msg)
    (t : Ω → M) (pk : Ω → Rho → M) (s' : Ω → Rho → L) (Wf : Ω → Coin → W)
    (sg : Ω → Coin → Ch → R × L × W) (N q : ℕ) (cs : Ω → ℕ → Coin)
    (adv : Ω → SA (M × Msg) W Ch (R × L × W) Msg ((Mg × Rho × (R × L × W)) × List Rho × List (Mg ×
      Rho)))
    (hq : ∀ ω, (adv ω).asks q) (hfit : ∀ ω, (adv ω).fits N) :
    (univ.filter fun p : ((M × Msg) × (W ⊕ Fin N) → Ch) × Ω =>
        shortEv ch A pr rt rnd up Nm B enc (t p.2) (pk p.2) (s' p.2)
          (fun x => (p.1 ∘ (progSys (fun μ => (t p.2, μ)) (Wf p.2) (sg p.2) N (cs p.2)).φ N)
            ((x.1, x.2.1), .inl x.2.2))
          (runSimP (progSys (fun μ => (t p.2, μ)) (Wf p.2) (sg p.2) N (cs p.2)) p.1
            ((adv p.2).lift N) 0 0 []).1).card
        * Fintype.card Ch ^ (q + N + 1)
      ≤ (univ.filter fun x : Ω × (Fin (q + N + 1) → Ch) => ∃ i : Fin (q + N + 1),
          winsAt (eW Wf cs N) (bW t Wf sg N cs adv fun ω o =>
            solOf A pr rt rnd up enc (t ω) (pk ω) (s' ω) o.1) t ch A up Nm B i x).card
        * Fintype.card Ch ^ Fintype.card ((M × Msg) × (W ⊕ Fin N)) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (prog_acc t Wf sg N q cs adv hq hfit ch A up Nm B
      (fun ω o => solOf A pr rt rnd up enc (t ω) (pk ω) (s' ω) o.1)
      (fun _ o => o.1.1.2.2.1) (fun ω o => by simp only [solOf]; abel))
  intro p hp
  obtain ⟨_, hc, hn⟩ := (mem_filter.mp hp).2
  exact mem_filter.mpr ⟨mem_univ _, hc, hn⟩

end counting

#print axioms prog_acc
#print axioms short_acc
