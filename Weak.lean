/-
`raccoon_reduction` with its three assumptions weakened.

Tweaks are g of uniform seeds in S, so a tweak may have any distribution a finite seed space
gives. The key map need not be injective: m bounds the seeds whose tweak gives one key, which
covers both the tweaks' min-entropy and keys shared between tweaks. The tweaks' secrets and
errors need not be bounded: the runs in which an issued one exceeds bs or be are counted.

`raccoon_reduction_weak`:
  Pr[real wins] ≤ Pr[short vector] + Pr[an issued tweak is large] + (q_h + 2(n+1))·m·n/|S|.
`big_runs` bounds the middle term by n·D/|Ω'| when each tweak is large for at most D of the ω'.
-/
import End

open Polynomial Classical

section guessing
variable {R L M W Msg Rho Out Ch S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Fintype Rho] [Fintype S]

/-- `toG` over seeds: a hash query at a key v names the seeds whose tweak gives v. -/
noncomputable def toGS (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M)
    (s' : Rho → L) (cs : ℕ → L × M) (H : M × Msg × W → Ch) :
    Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out → (ℕ → Rho) → ℕ → ℕ → Guesser S
  | .done _, _, _, _ => .done
  | .hash x k, pre, n, j =>
    .guess (Finset.univ.filter fun y => pk (g y) = x.1)
      (toGS g ch A p rt rnd enc t s ρ0 pk s' cs H
        (k (H (redirect (lookupN pk t ρ0 pre n) enc t x))) pre n j)
  | .rand k, pre, n, j =>
    .next fun y => toGS g ch A p rt rnd enc t s ρ0 pk s' cs H (k (g y))
      (Function.update pre n (g y)) (n + 1) j
  | .sign μ ρ k, pre, n, j =>
    if ∃ i, i < n ∧ pre i = ρ then
      toGS g ch A p rt rnd enc t s ρ0 pk s' cs H
        (k (some (conv A p rt rnd t (pk ρ) (s' ρ)
          (sign (ch ∘ H) A p rt rnd t s (enc μ ρ) (cs j).1 (cs j).2)))) pre n (j + 1)
    else toGS g ch A p rt rnd enc t s ρ0 pk s' cs H (k none) pre n j

theorem bad_hitS (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) (xs : ℕ → S) (cs : ℕ → L × M) (H : M × Msg × W → Ch) (N : ℕ)
    (hxs : ∀ i < N, ρs i = g (xs i))
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out) (m n j : ℕ) (Ms : List Msg)
    (pre : ℕ → Rho) (hN : n + m = N) (hpre : ∀ i < n, pre i = ρs i) (hfit : a.fits m)
    (hb : bad (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs) N H a n j Ms) :
    (toGS g ch A p rt rnd enc t s ρ0 pk s' cs H a pre n j).hit m (fun i : Fin m => xs (n + i)) := by
  induction a generalizing m n j Ms pre with
  | done o => exact hb.elim
  | hash x k ih =>
    simp only [toGS, Guesser.hit]
    simp only [bad] at hb
    have hφ : (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).φ n x
        = redirect (lookupN pk t ρ0 pre n) enc t x := by
      simp only [schemeSys, redirect, lookupN_congr pk t ρ0 ρs pre n (fun i hi => (hpre i hi).symm)]
    rcases hb with hb | hb
    · left
      obtain ⟨i, hni, hiN, hp⟩ := scheme_bad_query ch A p rt rnd enc t s ρ0 pk s' ρs cs n N
        (by omega) x hb
      refine ⟨⟨i - n, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show n + (i - n) = i by omega, ← hxs i hiN]
      exact hp
    · right
      rw [hφ] at hb
      exact ih _ m n j Ms pre hN hpre (hfit _) hb
  | rand k ih =>
    cases m with
    | zero => exact hfit.elim
    | succ m =>
      simp only [toGS, Guesser.hit]
      simp only [bad] at hb
      rcases hb with hb | hb
      · omega
      · have hρ : (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).ρs n = g (xs n) :=
          hxs n (by omega)
        rw [hρ] at hb
        have h0 : xs (n + ((0 : Fin (m + 1)) : ℕ)) = xs n := by simp
        have ht : Fin.tail (fun i : Fin (m + 1) => xs (n + i)) = fun i : Fin m => xs (n + 1 + i) := by
          funext i
          simp only [Fin.tail, Fin.val_succ]
          congr 1
          omega
        rw [h0, ht]
        refine ih (g (xs n)) m (n + 1) j Ms _ (by omega) ?_ (hfit _) hb
        intro i hi
        by_cases hin : i = n
        · rw [hin, Function.update_self]
          exact (hxs n (by omega)).symm
        · rw [Function.update_of_ne hin]
          exact hpre i (by omega)
  | sign μ ρ k ih =>
    simp only [toGS]
    simp only [bad] at hb
    have hiss : (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs).issued n ρ
        ↔ ∃ i, i < n ∧ pre i = ρ := by
      simp only [schemeSys]
      constructor
      · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rw [hpre i hi]; exact h⟩
      · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rw [← hpre i hi]; exact h⟩
    rcases hb with ⟨hi, hb⟩ | ⟨hi, hb⟩
    · rw [if_pos (hiss.mp hi)]
      exact ih _ m n (j + 1) (μ :: Ms) pre hN hpre (hfit _) hb
    · rw [if_neg (fun h => hi (hiss.mpr h))]
      exact ih _ m n j Ms pre hN hpre (hfit _) hb

/-- With at most m seeds to a key, the guesser names at most m seeds for each hash query. -/
theorem toGS_cost (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M)
    (s' : Rho → L) (cs : ℕ → L × M) (H : M × Msg × W → Ch) (m : ℕ)
    (hm : ∀ v, (Finset.univ.filter fun y : S => pk (g y) = v).card ≤ m)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out) (q : ℕ) (pre : ℕ → Rho) (n j : ℕ)
    (hq : a.asks q) : (toGS g ch A p rt rnd enc t s ρ0 pk s' cs H a pre n j).cost ≤ q * m := by
  induction a generalizing q pre n j with
  | done o => simp [toGS, Guesser.cost]
  | hash x k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      simp only [toGS, Guesser.cost]
      have h1 := hm x.1
      have h2 := ih (H (redirect (lookupN pk t ρ0 pre n) enc t x)) q pre n j (hq _)
      have h3 : (q + 1) * m = q * m + m := by ring
      omega
  | rand k ih =>
    simp only [toGS, Guesser.cost]
    exact Finset.sup_le fun y _ => ih (g y) q _ _ j (hq (g y))
  | sign μ ρ k ih =>
    simp only [toGS]
    split_ifs
    · exact ih _ q pre n (j + 1) (hq _)
    · exact ih _ q pre n j (hq _)

/-- The bad runs over N uniform seeds: at most q·m·N/|S| of them. -/
theorem bad_countS (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M)
    (s' : Rho → L) (cs : ℕ → L × M) (H : M × Msg × W → Ch) (m : ℕ)
    (hm : ∀ v, (Finset.univ.filter fun y : S => pk (g y) = v).card ≤ m) (N q : ℕ)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out) (hfit : a.fits N) (hq : a.asks q) :
    (Finset.univ.filter fun f : Fin N → S =>
        bad (schemeSys ch A p rt rnd enc t s ρ0 pk s' (str ρ0 N (g ∘ f)) cs) N H a 0 0 []).card
        * Fintype.card S
      ≤ q * m * N * Fintype.card S ^ N := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x0⟩⟩
  · rw [Fintype.card_eq_zero_iff.mpr hS]; simp
  let G := toGS g ch A p rt rnd enc t s ρ0 pk s' cs H a (fun _ => ρ0) 0 0
  have hsub : (Finset.univ.filter fun f : Fin N → S =>
        bad (schemeSys ch A p rt rnd enc t s ρ0 pk s' (str ρ0 N (g ∘ f)) cs) N H a 0 0 [])
      ⊆ Finset.univ.filter fun f : Fin N → S => G.hit N f := by
    intro f hf
    have hb := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := bad_hitS g ch A p rt rnd enc t s ρ0 pk s' (str ρ0 N (g ∘ f)) (str x0 N f) cs H N
      (fun i hi => by simp [str, hi]) a N 0 0 []
      (fun _ => ρ0) (by omega) (fun i hi => absurd hi (Nat.not_lt_zero i)) hfit hb
    have e : (fun i : Fin N => str x0 N f (0 + i)) = f := by
      funext i
      simp [str]
    rw [e] at this
    exact this
  calc _ ≤ (Finset.univ.filter fun f : Fin N → S => G.hit N f).card * Fintype.card S :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ G.cost * N * Fintype.card S ^ N := by convert adaptive_guess G N
    _ ≤ q * m * N * Fintype.card S ^ N :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (toGS_cost g ch A p rt rnd enc t s ρ0 pk s' cs H m hm a q _ 0 0 hq))

/-- Sees each value and names the values related to it. -/
def colG (rel : S → Finset S) : ℕ → Guesser S
  | 0 => .done
  | n + 1 => .next fun x => .guess (rel x) (colG rel n)

theorem colG_hit (rel : S → Finset S) (m : ℕ) (f : Fin m → S)
    (h : ∃ i j, i < j ∧ f j ∈ rel (f i)) : (colG rel m).hit m f := by
  induction m with
  | zero => obtain ⟨i, _⟩ := h; exact i.elim0
  | succ m ih =>
    simp only [colG, Guesser.hit]
    obtain ⟨i, j, hij, hr⟩ := h
    have hj : j ≠ 0 := fun e => by rw [e] at hij; exact absurd hij (Fin.not_lt_zero _)
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
    by_cases hi : i = 0
    · left
      rw [hi] at hr
      exact ⟨j', hr⟩
    · right
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      exact ih (Fin.tail f) ⟨i', j', Fin.succ_lt_succ_iff.mp hij, hr⟩

theorem colG_cost (rel : S → Finset S) (c : ℕ) (hc : ∀ x, (rel x).card ≤ c) (n : ℕ) :
    (colG rel n).cost ≤ n * c := by
  induction n with
  | zero => simp [colG, Guesser.cost]
  | succ n ih =>
    simp only [colG, Guesser.cost]
    refine Finset.sup_le fun x _ => ?_
    have := hc x
    have h3 : (n + 1) * c = n * c + c := by ring
    omega

/-- Seeds whose tweaks break `distinctKeys`: at most (N+1)·m·N/|S| of the N-tuples. -/
theorem col_count (g : S → Rho) (t : M) (ρ0 : Rho) (pk : Rho → M) (m : ℕ)
    (hm : ∀ v, (Finset.univ.filter fun y : S => pk (g y) = v).card ≤ m) (N : ℕ) :
    (Finset.univ.filter fun f : Fin N → S =>
        ¬ distinctKeys pk t ρ0 (str ρ0 N (g ∘ f)) N).card * Fintype.card S
      ≤ (N + 1) * m * N * Fintype.card S ^ N := by
  let rel : S → Finset S := fun x => Finset.univ.filter fun y => pk (g y) = pk (g x) ∧ g y ≠ g x
  let R0 : Finset S := Finset.univ.filter fun y => pk (g y) = t ∧ g y ≠ ρ0
  let G : Guesser S := .guess R0 (colG rel N)
  have hrel : ∀ x, (rel x).card ≤ m := fun x =>
    (Finset.card_le_card fun y hy => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩).trans (hm (pk (g x)))
  have hR0 : R0.card ≤ m :=
    (Finset.card_le_card fun y hy => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩).trans (hm t)
  have hcost : G.cost ≤ (N + 1) * m := by
    have := colG_cost rel m hrel N
    have h3 : (N + 1) * m = N * m + m := by ring
    simp only [G, Guesser.cost]
    omega
  have hstr : ∀ (f : Fin N → S) (i : ℕ) (hi : i < N), str ρ0 N (g ∘ f) i = g (f ⟨i, hi⟩) := by
    intro f i hi; simp [str, hi]
  have hsub : (Finset.univ.filter fun f : Fin N → S =>
        ¬ distinctKeys pk t ρ0 (str ρ0 N (g ∘ f)) N)
      ⊆ Finset.univ.filter fun f : Fin N → S => G.hit N f := by
    intro f hf
    have hd := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [G, Guesser.hit]
    unfold distinctKeys at hd
    rcases not_and_or.mp hd with h | h
    · right
      push_neg at h
      obtain ⟨i, hi, j, hj, he, hne⟩ := h
      rw [hstr f i hi, hstr f j hj] at he hne
      apply colG_hit
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm, hne.symm⟩⟩
      · subst heq; exact absurd rfl hne
      · exact ⟨⟨j, hj⟩, ⟨i, hi⟩, hgt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hne⟩⟩
    · left
      push_neg at h
      obtain ⟨i, hi, he, hne⟩ := h
      rw [hstr f i hi] at he hne
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hne⟩⟩
  calc _ ≤ (Finset.univ.filter fun f : Fin N → S => G.hit N f).card * Fintype.card S :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ G.cost * N * Fintype.card S ^ N := by convert adaptive_guess G N
    _ ≤ (N + 1) * m * N * Fintype.card S ^ N :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcost)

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

variable {Rho Sg Msg Coin Out : Type}

/-- `UntilBad'.fiber` with the runs outside `good` counted by fibres as well. -/
theorem UntilBad'.fiber2 {S : Ω' × T → Sys Q C Rho Sg Msg Coin} {N : ℕ}
    {a : Adv Q C Rho Sg Msg Out} {win : (Q → C) → Ω' × T → Out × ℕ × List Msg → Prop}
    {good : Ω' × T → Prop} (h : UntilBad' S N a win good) (B1 B2 c : ℕ)
    (hb : ∀ (H : Q → C) (ω' : Ω'),
      (Finset.univ.filter fun f : T => bad (S (ω', f)) N H a 0 0 []).card * c ≤ B1)
    (hg : ∀ ω' : Ω', (Finset.univ.filter fun f : T => ¬ good (ω', f)).card * c ≤ B2) :
    realWins S a win * (c * Fintype.card T)
      ≤ simWins S N a win * (c * Fintype.card T) + (B1 + B2) * allRuns Q C (Ω' × T) := by
  unfold UntilBad' at h
  unfold realWins simWins
  rw [allRuns_prod]
  have hB : Fintype.card {p : (Q → C) × (Ω' × T) // bad (S p.2) N p.1 a 0 0 []} * c
      ≤ Fintype.card ((Q → C) × Ω') * B1 := by
    convert fib_count (fun p : (Q → C) × (Ω' × T) => bad (S p.2) N p.1 a 0 0 []) B1 c
      (fun H ω' => by convert hb H ω')
  have hG : Fintype.card {p : (Q → C) × (Ω' × T) // ¬ good p.2} * c
      ≤ Fintype.card ((Q → C) × Ω') * B2 := by
    convert fib_count (fun p : (Q → C) × (Ω' × T) => ¬ good p.2) B2 c
      (fun _ ω' => by convert hg ω')
  generalize Fintype.card {p : (Q → C) × (Ω' × T) // bad (S p.2) N p.1 a 0 0 []} = Bd at h hB
  generalize Fintype.card {p : (Q → C) × (Ω' × T) // ¬ good p.2} = Gd at h hG
  generalize Fintype.card {p : (Q → C) × (Ω' × T) //
    win (p.1 ∘ (S p.2).φ N) p.2 (runSim (S p.2) p.1 a 0 0 [])} = X at h ⊢
  generalize Fintype.card {p : (Q → C) × (Ω' × T) //
    win p.1 p.2 (runReal (S p.2) p.1 a 0 0 [])} = Y at h ⊢
  generalize Fintype.card ((Q → C) × Ω') = K at hB hG ⊢
  generalize Fintype.card T = t at *
  nlinarith [Nat.mul_le_mul_right (c * t) h, Nat.mul_le_mul_right t hB,
    Nat.mul_le_mul_right t hG]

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
variable {R L M W Msg Rho Out Ch S Ω' : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Fintype Rho] [Fintype S]
  [Fintype Ω'] [Fintype M] [Fintype Msg] [Fintype W] [Fintype Ch]

/-- `scheme_real_le` for tweaks g of uniform seeds and a key map with at most m seeds to a
key:  Pr[real wins] ≤ Pr[reduction wins] + (q + N + 1)·m·N/|S|. -/
theorem scheme_real_leS (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Rho → Msg) (ρ0 : Rho) (t : Ω' → M) (s : Ω' → L)
    (pk : Ω' → Rho → M) (s' : Ω' → Rho → L) (cs : Ω' → ℕ → L × M) (N q m : ℕ)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out)
    (win : (M × Msg × W → Ch) → Ω' × (Fin N → S) → Out × ℕ × List Msg → Prop)
    (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (hpk0 : ∀ ω, pk ω ρ0 = t ω)
    (hm : ∀ ω v, (Finset.univ.filter fun y : S => pk ω (g y) = v).card ≤ m)
    (hfit : a.fits N) (hq : a.asks q) :
    realWins (fun ω : Ω' × (Fin N → S) => schemeSys ch A p rt rnd enc (t ω.1) (s ω.1) ρ0 (pk ω.1)
        (s' ω.1) (str ρ0 N (g ∘ ω.2)) (cs ω.1)) a win
        * (Fintype.card S * Fintype.card (Fin N → S))
      ≤ simWins (fun ω : Ω' × (Fin N → S) => schemeSys ch A p rt rnd enc (t ω.1) (s ω.1) ρ0
          (pk ω.1) (s' ω.1) (str ρ0 N (g ∘ ω.2)) (cs ω.1)) N a win
          * (Fintype.card S * Fintype.card (Fin N → S))
        + (q * m * N * Fintype.card S ^ N + (N + 1) * m * N * Fintype.card S ^ N)
          * allRuns (M × Msg × W) Ch (Ω' × (Fin N → S)) := by
  have h := scheme_until_bad ch A p rt rnd enc ρ0 (fun ω : Ω' × (Fin N → S) => t ω.1)
    (fun ω => s ω.1) (fun ω => pk ω.1) (fun ω => s' ω.1) (fun ω => str ρ0 N (g ∘ ω.2))
    (fun ω => cs ω.1) N a win henc (fun ω => hpk0 ω.1)
  exact h.fiber2 _ _ _
    (fun H ω' => bad_countS g ch A p rt rnd enc (t ω') (s ω') ρ0 (pk ω') (s' ω') (cs ω') H m
      (hm ω') N q a hfit hq)
    (fun ω' => col_count g (t ω') ρ0 (pk ω') m (hm ω') N)

end counting

/-- The reduction's converted forgery is fresh and a short vector under the oracle G. The run's
end o holds the forgery (μ, ρ, σ) and the messages asked. -/
def shortEv {R L M W Msg Rho Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup W] (ch : Ch → R) (A : L →ₗ[R] M) (p : R)
    (rt : M → M) (rnd : M → W) (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ)
    (enc : Msg → Rho → Msg) (t : M) (pk : Rho → M) (s' : Rho → L) (G : M × Msg × W → Ch)
    (o : (Msg × Rho × (R × L × W)) × ℕ × List Msg) : Prop :=
  (∀ m ∈ o.2.2, ∀ ρ', enc o.1.1 o.1.2.1 ≠ enc m ρ') ∧
    rverify (ch ∘ G) A up Nm Br t (enc o.1.1 o.1.2.1)
      (o.1.2.2.1, o.1.2.2.2.1 - o.1.2.2.1 • s' o.1.2.1, commit A p rt rnd (pk o.1.2.1) o.1.2.2)

section reduction
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg Rho Ch Ω' S : Type} [Fintype Rho] [Fintype S] [Fintype Ω'] [Fintype Msg] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]

/-- Runs in which an issued tweak is large: at most n·D/|Ω'| of them, when each tweak is large
for at most D of the ω'. -/
theorem big_runs {Q C : Type} [Fintype Q] [Fintype C] (g : S → Rho) (big : Ω' → Rho → Prop)
    (n D : ℕ) (hD : ∀ ρ, Fintype.card {ω' // big ω' ρ} ≤ D) :
    countRuns (fun p : (Q → C) × (Ω' × (Fin n → S)) => ∃ i : Fin n, big p.2.1 (g (p.2.2 i)))
      ≤ Fintype.card (Q → C) * (n * (D * Fintype.card (Fin n → S))) := by
  rw [countRuns_snd (fun ω : Ω' × (Fin n → S) => ∃ i : Fin n, big ω.1 (g (ω.2 i)))]
  refine Nat.mul_le_mul_left _ ?_
  rw [Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun ω : Ω' × (Fin n → S) => ∃ i : Fin n, big ω.1 (g (ω.2 i)))
      ⊆ (Finset.univ : Finset (Fin n)).biUnion fun i =>
        Finset.univ.filter fun ω : Ω' × (Fin n → S) => big ω.1 (g (ω.2 i)) := by
    intro ω hω
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hone : ∀ i : Fin n,
      (Finset.univ.filter fun ω : Ω' × (Fin n → S) => big ω.1 (g (ω.2 i))).card
        ≤ D * Fintype.card (Fin n → S) := by
    intro i
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ω : Ω' × (Fin n → S) => ω.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine (Finset.sum_le_sum (g := fun _ => D) fun f _ => ?_).trans
      (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm])
    refine le_trans ?_ (hD (g (f i)))
    rw [Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ω hω
      have h1 := Finset.mem_filter.mp hω
      have h2 := (Finset.mem_filter.mp h1.1).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [← h1.2]
      exact h2
    · intro ω hω ω' hω' e
      exact Prod.ext e ((Finset.mem_filter.mp hω).2.trans (Finset.mem_filter.mp hω').2.symm)
  calc _ ≤ ∑ i : Fin n,
        (Finset.univ.filter fun ω : Ω' × (Fin n → S) => big ω.1 (g (ω.2 i))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, D * Fintype.card (Fin n → S) := Finset.sum_le_sum fun i _ => hone i
    _ = n * (D * Fintype.card (Fin n → S)) := by simp

/-- `raccoon_reduction` for tweaks g of uniform seeds, a key map with at most m seeds to a key,
and tweaks whose secrets and errors are not bounded. The runs split three ways: the reduction's
converted forgery is a short vector (`shortEv`), or an issued tweak's secret or error exceeds bs or be, or the run is
among (q_h + 2(n+1))·m·n/|S| of all runs. -/
theorem raccoon_reduction_weak (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Rho → Msg) (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (ρ0 : Rho) (t : Ω' → MV q (Fin k × Fin N)) (sk : Ω' → MV q (Fin ℓ × Fin N))
    (pk : Ω' → Rho → MV q (Fin k × Fin N)) (s' : Ω' → Rho → MV q (Fin ℓ × Fin N))
    (e' : Ω' → Rho → MV q (Fin k × Fin N))
    (cs : Ω' → ℕ → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (n qh m : ℕ)
    (a : Adv (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N)) Ch Rho
      ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pk ω ρ0 = t ω)
    (hm : ∀ ω v, (Finset.univ.filter fun y : S => pk ω (g y) = v).card ≤ m)
    (hkey : ∀ ω ρ, pk ω ρ = t ω + A (s' ω ρ) + e' ω ρ)
    (hfit : a.fits n) (hq : a.asks qh) :
    realWins (fun ω : Ω' × (Fin n → S) => schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt)
        (rndV q Pw midw) enc (t ω.1) (sk ω.1) ρ0 (pk ω.1) (s' ω.1) (str ρ0 n (g ∘ ω.2)) (cs ω.1)) a
        (fun G ω o => (∃ i, i < n ∧ str ρ0 n (g ∘ ω.2) i = o.1.2.1) ∧ o.1.1 ∉ o.2.2 ∧
          verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk ω.1 o.1.2.1) o.1.1 o.1.2.2)
        * (Fintype.card S * Fintype.card (Fin n → S))
      ≤ countRuns (fun p : (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → Ch)
            × (Ω' × (Fin n → S)) =>
          shortEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc (t p.2.1) (pk p.2.1) (s' p.2.1) p.1
            (runSim (schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt)
              (rndV q Pw midw) enc (t p.2.1) (sk p.2.1) ρ0 (pk p.2.1) (s' p.2.1)
              (str ρ0 n (g ∘ p.2.2)) (cs p.2.1)) p.1 a 0 0 []))
          * (Fintype.card S * Fintype.card (Fin n → S))
        + countRuns (fun p : (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → Ch)
            × (Ω' × (Fin n → S)) =>
          ∃ i : Fin n, bs < ‖s' p.2.1 (g (p.2.2 i))‖ ∨ be < ‖e' p.2.1 (g (p.2.2 i))‖)
          * (Fintype.card S * Fintype.card (Fin n → S))
        + (qh * m * n * Fintype.card S ^ n + 2 * ((n + 1) * m * n * Fintype.card S ^ n))
          * allRuns (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N)) Ch
              (Ω' × (Fin n → S)) := by
  have h1 := scheme_real_leS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc ρ0 t
    sk pk s' cs n qh m a
    (fun G ω o => (∃ i, i < n ∧ str ρ0 n (g ∘ ω.2) i = o.1.2.1) ∧ o.1.1 ∉ o.2.2 ∧
      verify (ch ∘ G) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
        (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B (pk ω.1 o.1.2.1) o.1.1 o.1.2.2)
    henc hpk0 hm hfit hq
  refine split3 _ _ _ _ _ _ _
    (fun p => ¬ distinctKeys (pk p.2.1) (t p.2.1) ρ0 (str ρ0 n (g ∘ p.2.2)) n) h1
    (simWins_le _ n a _ _ ?_)
    (fun _ ω' => by convert col_count g (t ω') ρ0 (pk ω') m (hm ω') n)
  · rintro ⟨H, ω⟩ ⟨hiss, hfr, hv⟩
    by_cases hd : distinctKeys (pk ω.1) (t ω.1) ρ0 (str ρ0 n (g ∘ ω.2)) n
    swap
    · exact Or.inr hd
    by_cases hbig : ∃ i : Fin n, bs < ‖s' ω.1 (g (ω.2 i))‖ ∨ be < ‖e' ω.1 (g (ω.2 i))‖
    · exact Or.inl (Or.inr hbig)
    refine Or.inl (Or.inl ?_)
    push Not at hbig
    obtain ⟨u, hu, hc⟩ := hch _
    have hr := raccoon_win_residual ch (ch ∘ H) A B hPt hmidt hqt hPw hmidw hqw enc (t ω.1)
      (sk ω.1) ρ0 (pk ω.1) (s' ω.1) (e' ω.1) (str ρ0 n (g ∘ ω.2)) (cs ω.1) n hd (hkey ω.1) _ _ _
      Finset.univ u (fun i _ => hu i) (hv.1.trans hc) hiss hv
    obtain ⟨i, hi, hρ⟩ := hiss
    have hb := hbig ⟨i, hi⟩
    have e : g (ω.2 ⟨i, hi⟩) = str ρ0 n (g ∘ ω.2) i := by simp [str, hi]
    rw [e, hρ] at hb
    refine ⟨?_, rverify_mono hr ?_⟩
    · intro m hm ρ' he
      exact hfr ((henc _ _ _ _ he).1 ▸ hm)
    · rw [Finset.card_univ, Fintype.card_fin]
      gcongr
      · exact hb.1
      · exact hb.2

end reduction

#print axioms scheme_real_leS
#print axioms big_runs
#print axioms raccoon_reduction_weak
