/-
The reduction for chained tweaks, counted.

Tweaks are g of uniform seeds in a finite S, a child is its parent with the next one added, and
at most m seeds give one key under any parent. `bad_hitRun` says a bad run of `Game` is a hit of
`Hit.lean`, so `hit_count` bounds the bad runs and the runs that end with two handles on one
key. `scheme_real_leS`:  Pr[real wins] ≤ Pr[reduction wins] + 2·(q + N + 1)·m·N/|S|.
`raccoon_reduction_weak` splits the reduction's wins three ways: its converted forgery is a
short vector (`shortEv`), or a handle it issued has a secret or error over bs or be, or its run
ends with two handles on one key, which is another (q + N + 1)·m·N/|S|.
-/
import End
import Hit

open Polynomial Classical

section guessing
variable {R L M W Msg MsgB Rho Out Ch S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Fintype S]

/-- A bad run of the scheme's game is a hit: a hash query named a key that a later child got. -/
theorem bad_hitRun (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (ρs : ℕ → Rho) (cs : ℕ → L × M)
    (G : M × MsgB × W → Ch) (F : List Rho)
    (a : Adv (M × MsgB × W) Ch Rho (R × L × W) Msg Out) (I : List Rho) (j : ℕ) (Ms : List (Msg ×
      Rho))
    (V : Finset M)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (hF : (runReal (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs) G a I j Ms).2.1 = F)
    (hb : bad (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs) F G a I j Ms) :
    hitRun (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs) (fun _ => G)
      ((schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs).signR G) pk t (kqOf enc t)
      a I j V := by
  induction a generalizing I j Ms V with
  | done o => exact hb.elim
  | hash x k ih =>
    simp only [bad] at hb
    simp only [runReal] at hF
    simp only [hitRun]
    rcases hb with hb | hb
    · obtain ⟨E, hE⟩ := runReal_suffix (schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs)
        G (k (G x)) I j Ms
      rw [hF] at hE
      rw [← hE] at hb
      obtain ⟨ρ, hρ, hp⟩ := scheme_bad_query ch A p rt rnd enc t s ρ0 pk s' step ok ρs cs I E x
        henc hb
      refine hit_of_new_key _ _ _ pk t _ _ I j Ms _ E ?_ ⟨ρ, hρ, ?_⟩
      · rw [← runReal_gen, hF, hE]
      · rw [hp]; exact Finset.mem_insert_self _ _
    · exact ih _ I j Ms _ hF hb
  | rand par k ih =>
    simp only [bad] at hb
    simp only [runReal] at hF
    simp only [hitRun]
    rcases hb with ⟨ho, hb⟩ | ⟨ho, hb⟩
    · simp only [ho, ↓reduceIte] at hF
      exact Or.inl ⟨ho, Or.inr (ih _ _ j Ms V hF hb)⟩
    · simp only [ho, ↓reduceIte] at hF
      exact Or.inr ⟨ho, ih _ I j Ms V hF hb⟩
  | sign μ ρ k ih =>
    simp only [bad] at hb
    simp only [runReal] at hF
    simp only [hitRun]
    rcases hb with ⟨hi, hb⟩ | ⟨hi, hb⟩
    · simp only [hi, ↓reduceIte] at hF
      exact Or.inl ⟨hi, ih _ I (j + 1) ((μ, ρ) :: Ms) V hF hb⟩
    · simp only [hi, ↓reduceIte] at hF
      exact Or.inr ⟨hi, ih _ I j Ms V hF hb⟩

variable (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
  (enc : Msg → Option M → MsgB) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
  (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (cs : ℕ → L × M)

/-- The scheme's system on the seeds f. -/
noncomputable def sysS (N : ℕ) (f : Fin N → S) : Sys (M × MsgB × W) Ch Rho (R × L × W) Msg (L × M)
  :=
  schemeSys ch A p rt rnd enc t s ρ0 pk s' step ok (str ρ0 N (g ∘ f)) cs

/-- The bad runs over N uniform seeds, with the oracle and everything else fixed. -/
theorem bad_countS (G : M × MsgB × W → Ch) (m : ℕ)
    (hm : ∀ par v, (Finset.univ.filter fun y : S => pk (step par (g y)) = v).card ≤ m)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (x0 : S) (N q : ℕ) (a : Adv (M × MsgB × W) Ch Rho (R × L × W) Msg Out)
    (hfit : a.fits N) (hq : a.asks q) :
    (Finset.univ.filter fun f : Fin N → S =>
        bad (sysS g ch A p rt rnd enc t s ρ0 pk s' step ok cs N f)
          (fin (sysS g ch A p rt rnd enc t s ρ0 pk s' step ok cs N f) G a) G a [] 0 []).card
        * Fintype.card S
      ≤ (q + N + 1) * m * N * Fintype.card S ^ N := by
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (hit_count g N (sysS g ch A p rt rnd enc t s ρ0 pk s' step ok cs N) ρ0 step ok cs
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun f i hi => by simp [sysS, schemeSys, str, hi]) (fun _ => G)
      (fun ρ μ c => sign (ch ∘ G) A p rt rnd (pk ρ) (s + s' ρ) (enc μ none) c.1 c.2) pk t (kqOf enc
        t)
      m hm x0 a q hq hfit)
  intro f hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact bad_hitRun ch A p rt rnd enc t s ρ0 pk s' step ok _ cs G _ a [] 0 [] ∅ henc rfl
    (Finset.mem_filter.mp hf).2

/-- The seeds on which the real run ends with two handles on one key. -/
theorem col_countS (G : M × MsgB × W → Ch) (m : ℕ)
    (hm : ∀ par v, (Finset.univ.filter fun y : S => pk (step par (g y)) = v).card ≤ m)
    (x0 : S) (N q : ℕ) (a : Adv (M × MsgB × W) Ch Rho (R × L × W) Msg Out)
    (hfit : a.fits N) (hq : a.asks q) :
    (Finset.univ.filter fun f : Fin N → S =>
        ¬ distinctKeys pk t ρ0
          (fin (sysS g ch A p rt rnd enc t s ρ0 pk s' step ok cs N f) G a)).card
        * Fintype.card S
      ≤ (q + N + 1) * m * N * Fintype.card S ^ N := by
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (hit_count g N (sysS g ch A p rt rnd enc t s ρ0 pk s' step ok cs N) ρ0 step ok cs
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun f i hi => by simp [sysS, schemeSys, str, hi]) (fun _ => G)
      (fun ρ μ c => sign (ch ∘ G) A p rt rnd (pk ρ) (s + s' ρ) (enc μ none) c.1 c.2) pk t (kqOf enc
        t)
      m hm x0 a q hq hfit)
  intro f hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra hh
  apply (Finset.mem_filter.mp hf).2
  have := distinct_of_not_hit (sysS g ch A p rt rnd enc t s ρ0 pk s' step ok cs N f) (fun _ => G)
    (fun ρ μ c => sign (ch ∘ G) A p rt rnd (pk ρ) (s + s' ρ) (enc μ none) c.1 c.2) pk t (kqOf enc
      t) ρ0
    a [] 0 [] ∅ ⟨fun ρ hρ => absurd hρ List.not_mem_nil, fun ρ hρ => absurd hρ List.not_mem_nil⟩ hh
  unfold distinctKeys fin
  rw [runReal_gen]
  exact this

/-- The seeds on which the reduction's run ends with two handles on one key. -/
theorem col_countSim (H : M × MsgB × W → Ch) (m : ℕ)
    (hm : ∀ par v, (Finset.univ.filter fun y : S => pk (step par (g y)) = v).card ≤ m)
    (x0 : S) (N q : ℕ) (a : Adv (M × MsgB × W) Ch Rho (R × L × W) Msg Out)
    (hfit : a.fits N) (hq : a.asks q) :
    (Finset.univ.filter fun f : Fin N → S =>
        ¬ distinctKeys pk t ρ0
          (runSim (sysS g ch A p rt rnd enc t s ρ0 pk s' step ok cs N f) H a [] 0 []).2.1).card
        * Fintype.card S
      ≤ (q + N + 1) * m * N * Fintype.card S ^ N := by
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (hit_count g N (sysS g ch A p rt rnd enc t s ρ0 pk s' step ok cs N) ρ0 step ok cs
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun f i hi => by simp [sysS, schemeSys, str, hi])
      (fun I x => H (redir (lookupL pk t ρ0 I) enc t x))
      (fun ρ μ c => conv A p rt rnd t (pk ρ) (s' ρ)
        (sign (ch ∘ H) A p rt rnd t s (enc μ (some (pk ρ))) c.1 c.2)) pk t (kqOf enc t)
      m hm x0 a q hq hfit)
  intro f hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra hh
  apply (Finset.mem_filter.mp hf).2
  have := distinct_of_not_hit (sysS g ch A p rt rnd enc t s ρ0 pk s' step ok cs N f)
    (fun I x => H (redir (lookupL pk t ρ0 I) enc t x))
    (fun ρ μ c => conv A p rt rnd t (pk ρ) (s' ρ)
      (sign (ch ∘ H) A p rt rnd t s (enc μ (some (pk ρ))) c.1 c.2)) pk t (kqOf enc t) ρ0
    a [] 0 [] ∅ ⟨fun ρ hρ => absurd hρ List.not_mem_nil, fun ρ hρ => absurd hρ List.not_mem_nil⟩ hh
  unfold distinctKeys
  rw [runSim_gen]
  exact this

end guessing

section fibres
variable {Q C Ω' T : Type} [Fintype Q] [Fintype C] [Fintype Ω'] [Fintype T]

/-- Counting by fibres: if for each oracle and ω' at most B/c of the f have P, then at most
B/c of all runs have P. -/
theorem fib_count (P : (Q → C) × (Ω' × T) → Prop) (B c : ℕ)
    (hb : ∀ (H : Q → C) (ω' : Ω'), (Finset.univ.filter fun f : T => P (H, (ω', f))).card * c ≤ B) :
    Fintype.card {p : (Q → C) × (Ω' × T) // P p} * c ≤ Fintype.card ((Q → C) × Ω') * B := by
  let Bd := (Finset.univ : Finset ((Q → C) × (Ω' × T))).filter P
  have hBd : Fintype.card {p : (Q → C) × (Ω' × T) // P p} = Bd.card := by
    rw [Fintype.card_subtype]
  have hfib : ∀ x : (Q → C) × Ω', (Bd.filter fun p => (p.1, p.2.1) = x).card * c ≤ B := by
    intro x
    refine le_trans (Nat.mul_le_mul_right _ ?_) (hb x.1 x.2)
    refine Finset.card_le_card_of_injOn (fun p => p.2.2) ?_ ?_
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := (Finset.mem_filter.mp h1.1).2
      have e : p = (x.1, (x.2, p.2.2)) := by
        rw [← h1.2]
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [e] at h2
      exact h2
    · intro p hp p' hp' hpp
      have h1 := (Finset.mem_filter.mp hp).2
      have h1' := (Finset.mem_filter.mp hp').2
      have e1 := congrArg Prod.fst (h1.trans h1'.symm)
      have e2 := congrArg Prod.snd (h1.trans h1'.symm)
      simp only at e1 e2 hpp
      exact Prod.ext e1 (Prod.ext e2 hpp)
  rw [hBd, Finset.card_eq_sum_card_fiberwise (f := fun p : (Q → C) × (Ω' × T) => (p.1, p.2.1))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun x _ => hfib x) ?_
  simp

/-- Runs with a property of ω alone. -/
theorem countRuns_snd {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    countRuns (fun p : (Q → C) × Ω => P p.2) = Fintype.card (Q → C) * Fintype.card {ω // P ω} := by
  unfold countRuns
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have : (Finset.univ.filter fun p : (Q → C) × Ω => P p.2)
      = (Finset.univ : Finset (Q → C)) ×ˢ Finset.univ.filter P := by
    ext p; simp
  rw [this, Finset.card_product, Finset.card_univ]

theorem countRuns_or {Ω : Type} [Fintype Ω] (P P' : (Q → C) × Ω → Prop) :
    countRuns (fun p => P p ∨ P' p) ≤ countRuns P + countRuns P' := by
  unfold countRuns
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, Finset.filter_or]
  exact Finset.card_union_le _ _

theorem allRuns_prod :
    allRuns Q C (Ω' × T) = Fintype.card ((Q → C) × Ω') * Fintype.card T := by
  unfold allRuns
  simp only [Fintype.card_prod]; ring

end fibres

section fibres
variable {Q C Ω' T : Type} [Fintype Q] [Fintype C] [Fintype Ω'] [Fintype T]

/-- Splits the reduction's wins three ways, with the third counted by fibres. -/
theorem split3 (Y X b1 b2 c : ℕ) (P1 P2 P3 : (Q → C) × (Ω' × T) → Prop)
    (h1 : Y * (c * Fintype.card T) ≤ X * (c * Fintype.card T) + (b1 + b2) * allRuns Q C (Ω' × T))
    (h2 : X ≤ countRuns (fun p => (P1 p ∨ P2 p) ∨ P3 p))
    (h3 : ∀ (H : Q → C) (ω' : Ω'),
      (Finset.univ.filter fun f : T => P3 (H, (ω', f))).card * c ≤ b2) :
    Y * (c * Fintype.card T)
      ≤ countRuns P1 * (c * Fintype.card T) + countRuns P2 * (c * Fintype.card T)
        + (b1 + 2 * b2) * allRuns Q C (Ω' × T) := by
  have h4 := h2.trans ((countRuns_or (fun p => P1 p ∨ P2 p) P3).trans
    (Nat.add_le_add_right (countRuns_or P1 P2) _))
  have hG : countRuns P3 * c ≤ Fintype.card ((Q → C) × Ω') * b2 := fib_count P3 b2 c h3
  rw [allRuns_prod] at h1 ⊢
  generalize countRuns P1 = p1 at *
  generalize countRuns P2 = p2 at *
  generalize countRuns P3 = p3 at *
  generalize Fintype.card ((Q → C) × Ω') = K at *
  generalize Fintype.card T = t at *
  nlinarith [Nat.mul_le_mul_right (c * t) h4, Nat.mul_le_mul_right t hG]

end fibres

section counting
variable {R L M W Msg MsgB Rho Out Ch S Ω' : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Fintype S]
  [Fintype Ω'] [Fintype M] [Fintype MsgB] [Fintype W] [Fintype Ch]

/-- The reduction for the scheme, counted over the oracle, ω' and N uniform seeds:
Pr[real wins] ≤ Pr[reduction wins] + 2·(q + N + 1)·m·N/|S|. -/
theorem scheme_real_leS (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (t : Ω' → M) (s : Ω' → L)
    (pk : Ω' → Rho → M) (s' : Ω' → Rho → L) (step : Rho → Rho → Rho)
    (ok : List Rho → Rho → Prop) (cs : Ω' → ℕ → L × M) (N q m : ℕ) (x0 : S)
    (a : Adv (M × MsgB × W) Ch Rho (R × L × W) Msg Out)
    (win : (M × MsgB × W → Ch) → Ω' × (Fin N → S) → Out × List Rho × List (Msg × Rho) → Prop)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (hpk0 : ∀ ω, pk ω ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S => pk ω (step par (g y)) = v).card ≤ m)
    (hfit : a.fits N) (hq : a.asks q) :
    realWins (fun ω : Ω' × (Fin N → S) => sysS g ch A p rt rnd enc (t ω.1) (s ω.1) ρ0 (pk ω.1)
        (s' ω.1) step ok (cs ω.1) N ω.2) a win
        * (Fintype.card S * Fintype.card (Fin N → S))
      ≤ simWins (fun ω : Ω' × (Fin N → S) => sysS g ch A p rt rnd enc (t ω.1) (s ω.1) ρ0
          (pk ω.1) (s' ω.1) step ok (cs ω.1) N ω.2) a win
          * (Fintype.card S * Fintype.card (Fin N → S))
        + ((q + N + 1) * m * N * Fintype.card S ^ N + (q + N + 1) * m * N * Fintype.card S ^ N)
          * allRuns (M × MsgB × W) Ch (Ω' × (Fin N → S)) := by
  have h := scheme_until_bad ch A p rt rnd enc ρ0 (fun ω : Ω' × (Fin N → S) => t ω.1)
    (fun ω => s ω.1) (fun ω => pk ω.1) (fun ω => s' ω.1) step ok (fun ω => str ρ0 N (g ∘ ω.2))
    (fun ω => cs ω.1) a win henc (fun ω => hpk0 ω.1)
  exact h.fiber _ _ _
    (fun G ω' => bad_countS g ch A p rt rnd enc (t ω') (s ω') ρ0 (pk ω') (s' ω') step ok (cs ω')
      G m (hm ω') henc x0 N q a hfit hq)
    (fun G ω' => col_countS g ch A p rt rnd enc (t ω') (s ω') ρ0 (pk ω') (s' ω') step ok (cs ω')
      G m (hm ω') x0 N q a hfit hq)

end counting

/-- The reduction's converted forgery is fresh and a short vector under the oracle G. The run's
end o holds the forgery (μ, ρ, σ) and the message and handle of every signature given. -/
def shortEv {R L M W Msg MsgB Rho Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup W] (ch : Ch → R) (A : L →ₗ[R] M) (p : R)
    (rt : M → M) (rnd : M → W) (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ)
    (enc : Msg → Option M → MsgB) (t : M) (pk : Rho → M) (s' : Rho → L) (G : M × MsgB × W → Ch)
    (o : (Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) : Prop :=
  (∀ m ∈ o.2.2, enc o.1.1 (some (pk o.1.2.1)) ≠ enc m.1 (some (pk m.2))) ∧
    rverify (ch ∘ G) A up Nm Br t (enc o.1.1 (some (pk o.1.2.1)))
      (o.1.2.2.1, o.1.2.2.2.1 - o.1.2.2.1 • s' o.1.2.1, commit A p rt rnd (pk o.1.2.1) o.1.2.2)

section reduction
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω' S : Type} [Fintype S] [Fintype Ω'] [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]

/-- The reduction for chained tweaks g of uniform seeds, a key map with at most m seeds to a
key under any parent, and tweaks whose secrets and errors are not bounded. The runs split three
ways: the reduction's converted forgery is a short vector (`shortEv`), or a handle the
reduction issued has a secret or error over bs or be, or the run is among
3·(q_h + n + 1)·m·n/|S| of all runs. -/
theorem raccoon_reduction_weak (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω' → MV q (Fin k × Fin N)) (sk : Ω' → MV q (Fin ℓ × Fin N))
    (pk : Ω' → Rho → MV q (Fin k × Fin N)) (s' : Ω' → Rho → MV q (Fin ℓ × Fin N))
    (e' : Ω' → Rho → MV q (Fin k × Fin N)) (step : Rho → Rho → Rho)
    (ok : List Rho → Rho → Prop)
    (cs : Ω' → ℕ → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (n qh m : ℕ) (x0 : S)
    (a : Adv (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch Rho
      ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pk ω ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S => pk ω (step par (g y)) = v).card ≤ m)
    (hkey : ∀ ω ρ, pk ω ρ = t ω + A (s' ω ρ) + e' ω ρ)
    (h0 : ∀ ω, ‖s' ω ρ0‖ ≤ bs ∧ ‖e' ω ρ0‖ ≤ be)
    (hfit : a.fits n) (hq : a.asks qh) :
    realWins (fun ω : Ω' × (Fin n → S) => sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt)
        (rndV q Pw midw) enc (t ω.1) (sk ω.1) ρ0 (pk ω.1) (s' ω.1) step ok (cs ω.1) n ω.2) a
        (fun G ω o => (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk ω.1 o.1.2.1) (enc o.1.1 none) o.1.2.2)
        * (Fintype.card S * Fintype.card (Fin n → S))
      ≤ countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
            × (Ω' × (Fin n → S)) =>
          shortEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc (t p.2.1) (pk p.2.1) (s' p.2.1) p.1
            (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt)
              (rndV q Pw midw) enc (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1) step ok
              (cs p.2.1) n p.2.2) p.1 a [] 0 []))
          * (Fintype.card S * Fintype.card (Fin n → S))
        + countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
            × (Ω' × (Fin n → S)) =>
          ∃ ρ ∈ (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt)
              (rndV q Pw midw) enc (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1) step ok
              (cs p.2.1) n p.2.2) p.1 a [] 0 []).2.1,
            bs < ‖s' p.2.1 ρ‖ ∨ be < ‖e' p.2.1 ρ‖)
          * (Fintype.card S * Fintype.card (Fin n → S))
        + ((qh + n + 1) * m * n * Fintype.card S ^ n
            + 2 * ((qh + n + 1) * m * n * Fintype.card S ^ n))
          * allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
              (Ω' × (Fin n → S)) := by
  have h1 := scheme_real_leS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc ρ0 t
    sk pk s' step ok cs n qh m x0 a
    (fun G ω o => (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
      verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
        (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk ω.1 o.1.2.1) (enc o.1.1 none) o.1.2.2)
    henc hpk0 hm hfit hq
  refine split3 _ _ _ _ _ _ _
    (fun p => ¬ distinctKeys (pk p.2.1) (t p.2.1) ρ0
      (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt)
        (rndV q Pw midw) enc (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1) step ok
        (cs p.2.1) n p.2.2) p.1 a [] 0 []).2.1) h1
    (simWins_le _ a _ _ ?_)
    (fun H ω' => by
      convert col_countSim g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc (t ω')
        (sk ω') ρ0 (pk ω') (s' ω') step ok (cs ω') H m (hm ω') x0 n qh a hfit hq)
  · rintro ⟨H, ω⟩ ⟨hiss, hfr, hv⟩
    by_cases hd : distinctKeys (pk ω.1) (t ω.1) ρ0
      (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt)
        (rndV q Pw midw) enc (t ω.1) (sk ω.1) ρ0 (pk ω.1) (s' ω.1) step ok
        (cs ω.1) n ω.2) H a [] 0 []).2.1
    swap
    · exact Or.inr hd
    by_cases hbig : ∃ ρ ∈ (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt)
        (rndV q Pw midw) enc (t ω.1) (sk ω.1) ρ0 (pk ω.1) (s' ω.1) step ok
        (cs ω.1) n ω.2) H a [] 0 []).2.1, bs < ‖s' ω.1 ρ‖ ∨ be < ‖e' ω.1 ρ‖
    · exact Or.inl (Or.inr hbig)
    refine Or.inl (Or.inl ?_)
    push Not at hbig
    obtain ⟨u, hu, hc⟩ := hch _
    have hr := raccoon_win_residual ch (ch ∘ H) A B hPt hmidt hqt hPw hmidw hqw enc (t ω.1)
      (sk ω.1) ρ0 (pk ω.1) (s' ω.1) (e' ω.1) step ok (str ρ0 n (g ∘ ω.2)) (cs ω.1) _ hd
      (hpk0 ω.1) henc (hkey ω.1) _ _ _ Finset.univ u (fun i _ => hu i) (hv.1.trans hc) hiss hv
    have hb := hiss.elim (fun h => by rw [h]; exact h0 ω.1) (hbig _)
    refine ⟨?_, rverify_mono hr ?_⟩
    · intro m hm he
      obtain ⟨e1, e2⟩ := henc _ _ _ _ he
      have e2 := Option.some.inj e2
      have hmay := (runSim_asked _ H a [] 0 [] m hm).resolve_left (by simp)
      have hρ := keys_eq (pk ω.1) (t ω.1) ρ0 _ hd (hpk0 ω.1) _ _ hiss hmay e2
      rw [e1, hρ] at hfr
      exact hfr hm
    · rw [Finset.card_univ, Fintype.card_fin]
      gcongr
      · exact hb.1
      · exact hb.2

end reduction

#print axioms bad_hitRun
#print axioms scheme_real_leS
#print axioms raccoon_reduction_weak
