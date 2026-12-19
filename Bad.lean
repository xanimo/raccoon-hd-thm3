/-
The bad runs of the scheme's game are hits of an adaptive guesser.

With the oracle, the keys and the signer's coins fixed, the adversary is a tree over the
tweaks alone: `toG` turns each hash query at a key v into the guess {ρ | pk ρ = v} and each
call for a tweak into `next`. `bad_hit` says a bad run of `Game` is a hit of that guesser on
the tweaks, so `Count.adaptive_guess` counts the bad runs.
-/
import Joined
import Count

open Classical

variable {R L M W Msg Rho Out Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Fintype Rho]

/-- The adversary asks for at most m tweaks on any path. -/
def Adv.fits {Q C Rho Sg Msg Out : Type} : Adv Q C Rho Sg Msg Out → ℕ → Prop
  | .done _, _ => True
  | .hash _ k, m => ∀ c, (k c).fits m
  | .rand _, 0 => False
  | .rand k, m + 1 => ∀ ρ, (k ρ).fits m
  | .sign _ _ k, m => ∀ o, (k o).fits m

theorem lookupN_congr (pk : Rho → M) (t : M) (ρ0 : Rho) (ρs ρs' : ℕ → Rho) (n : ℕ)
    (h : ∀ i < n, ρs i = ρs' i) (v : M) :
    lookupN pk t ρ0 ρs n v = lookupN pk t ρ0 ρs' n v := by
  unfold lookupN
  by_cases hv : v = t
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv]
    by_cases he : ∃ i, i < n ∧ pk (ρs i) = v
    · have he' : ∃ i, i < n ∧ pk (ρs' i) = v := by
        obtain ⟨i, hi, hp⟩ := he
        exact ⟨i, hi, by rw [← h i hi]; exact hp⟩
      rw [dif_pos he, dif_pos he']
      have h1 : Nat.find he' ≤ Nat.find he := Nat.find_min' he'
        ⟨(Nat.find_spec he).1, by rw [← h _ (Nat.find_spec he).1]; exact (Nat.find_spec he).2⟩
      have h2 : Nat.find he ≤ Nat.find he' := Nat.find_min' he
        ⟨(Nat.find_spec he').1, by rw [h _ (Nat.find_spec he').1]; exact (Nat.find_spec he').2⟩
      have e : Nat.find he = Nat.find he' := le_antisymm h2 h1
      rw [e, h _ (Nat.find_spec he').1]
    · have he' : ¬ ∃ i, i < n ∧ pk (ρs' i) = v := by
        rintro ⟨i, hi, hp⟩
        exact he ⟨i, hi, by rw [h i hi]; exact hp⟩
      rw [dif_neg he, dif_neg he']

/-- The adversary as a guesser of tweaks, given the oracle, the keys and the coins. `pre` holds
the n tweaks seen so far and j counts signatures. -/
noncomputable def toG (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (cs : ℕ → L × M) (H : M × Msg × W → Ch) :
    Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out → (ℕ → Rho) → ℕ → ℕ → Guesser Rho
  | .done _, _, _, _ => .done
  | .hash x k, pre, n, j =>
    .guess (Finset.univ.filter fun ρ => pk ρ = x.1)
      (toG ch A p rt rnd enc t s ρ0 pk s' cs H
        (k (H (redirect (lookupN pk t ρ0 pre n) enc t x))) pre n j)
  | .rand k, pre, n, j =>
    .next fun ρ => toG ch A p rt rnd enc t s ρ0 pk s' cs H (k ρ) (Function.update pre n ρ) (n + 1) j
  | .sign μ ρ k, pre, n, j =>
    if ∃ i, i < n ∧ pre i = ρ then
      toG ch A p rt rnd enc t s ρ0 pk s' cs H
        (k (some (conv A p rt rnd t (pk ρ) (s' ρ)
          (sign (ch ∘ H) A p rt rnd t s (enc μ ρ) (cs j).1 (cs j).2)))) pre n (j + 1)
    else toG ch A p rt rnd enc t s ρ0 pk s' cs H (k none) pre n j

/-- A bad run is a hit: some hash query named a key that a later tweak gives. -/
theorem bad_hit (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) (H : M × Msg × W → Ch) (N : ℕ)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out) (m n j : ℕ) (Ms : List Msg)
    (pre : ℕ → Rho) (hN : n + m = N) (hpre : ∀ i < n, pre i = ρs i) (hfit : a.fits m)
    (hb : bad (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs) N H a n j Ms) :
    (toG ch A p rt rnd enc t s ρ0 pk s' cs H a pre n j).hit m (fun i : Fin m => ρs (n + i)) := by
  induction a generalizing m n j Ms pre with
  | done o => exact hb.elim
  | hash x k ih =>
    simp only [toG, Guesser.hit]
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
      rw [show n + (i - n) = i by omega]
      exact hp
    · right
      rw [hφ] at hb
      exact ih _ m n j Ms pre hN hpre (hfit _) hb
  | rand k ih =>
    cases m with
    | zero => exact hfit.elim
    | succ m =>
      simp only [toG, Guesser.hit]
      simp only [bad] at hb
      rcases hb with hb | hb
      · omega
      · have h0 : ρs (n + ((0 : Fin (m + 1)) : ℕ)) = ρs n := by simp
        have ht : Fin.tail (fun i : Fin (m + 1) => ρs (n + i)) = fun i : Fin m => ρs (n + 1 + i) := by
          funext i
          simp only [Fin.tail, Fin.val_succ]
          congr 1
          omega
        rw [h0, ht]
        refine ih (ρs n) m (n + 1) j Ms _ (by omega) ?_ (hfit _) hb
        intro i hi
        by_cases hin : i = n
        · rw [hin, Function.update_self]
        · rw [Function.update_of_ne hin]
          exact hpre i (by omega)
  | sign μ ρ k ih =>
    simp only [toG]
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

/-- The adversary asks the hash at most q times on any path. -/
def Adv.asks {Q C Rho Sg Msg Out : Type} : Adv Q C Rho Sg Msg Out → ℕ → Prop
  | .done _, _ => True
  | .hash _ _, 0 => False
  | .hash _ k, q + 1 => ∀ c, (k c).asks q
  | .rand k, q => ∀ ρ, (k ρ).asks q
  | .sign _ _ k, q => ∀ o, (k o).asks q

/-- With one tweak to a key, the guesser names at most one tweak for each hash query. -/
theorem toG_cost (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (cs : ℕ → L × M) (H : M × Msg × W → Ch) (hpk : Function.Injective pk)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out) (q : ℕ) (pre : ℕ → Rho) (n j : ℕ)
    (hq : a.asks q) : (toG ch A p rt rnd enc t s ρ0 pk s' cs H a pre n j).cost ≤ q := by
  induction a generalizing q pre n j with
  | done o => simp [toG, Guesser.cost]
  | hash x k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      simp only [toG, Guesser.cost]
      have h1 : (Finset.univ.filter fun ρ => pk ρ = x.1).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb =>
          hpk ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have h2 := ih (H (redirect (lookupN pk t ρ0 pre n) enc t x)) q pre n j (hq _)
      omega
  | rand k ih =>
    simp only [toG, Guesser.cost]
    exact Finset.sup_le fun ρ _ => ih ρ q _ _ j (hq ρ)
  | sign μ ρ k ih =>
    simp only [toG]
    split_ifs
    · exact ih _ q pre n (j + 1) (hq _)
    · exact ih _ q pre n j (hq _)

/-- The stream a tuple of N tweaks starts. -/
def str (ρ0 : Rho) (N : ℕ) (f : Fin N → Rho) (i : ℕ) : Rho := if h : i < N then f ⟨i, h⟩ else ρ0

/-- The bad runs, counted over N uniform tweaks with everything else fixed: an adversary that
asks the hash q times and for at most N tweaks is bad on at most q·N/|Rho| of them. -/
theorem bad_count (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (cs : ℕ → L × M) (H : M × Msg × W → Ch) (hpk : Function.Injective pk) (N q : ℕ)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out) (hfit : a.fits N) (hq : a.asks q) :
    (Finset.univ.filter fun f : Fin N → Rho =>
        bad (schemeSys ch A p rt rnd enc t s ρ0 pk s' (str ρ0 N f) cs) N H a 0 0 []).card
        * Fintype.card Rho
      ≤ q * N * Fintype.card Rho ^ N := by
  let g := toG ch A p rt rnd enc t s ρ0 pk s' cs H a (fun _ => ρ0) 0 0
  have hsub : (Finset.univ.filter fun f : Fin N → Rho =>
        bad (schemeSys ch A p rt rnd enc t s ρ0 pk s' (str ρ0 N f) cs) N H a 0 0 [])
      ⊆ Finset.univ.filter fun f : Fin N → Rho => g.hit N f := by
    intro f hf
    have hb := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := bad_hit ch A p rt rnd enc t s ρ0 pk s' (str ρ0 N f) cs H N a N 0 0 []
      (fun _ => ρ0) (by omega) (fun i hi => absurd hi (Nat.not_lt_zero i)) hfit hb
    have e : (fun i : Fin N => str ρ0 N f (0 + i)) = f := by
      funext i
      simp [str]
    rw [e] at this
    exact this
  calc _ ≤ (Finset.univ.filter fun f : Fin N → Rho => g.hit N f).card * Fintype.card Rho :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ g.cost * N * Fintype.card Rho ^ N := by convert adaptive_guess g N
    _ ≤ q * N * Fintype.card Rho ^ N :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (toG_cost ch A p rt rnd enc t s ρ0 pk s' cs H hpk a q _ 0 0 hq))

section counting
variable {Ω' : Type} [Fintype Ω'] [Fintype M] [Fintype Msg] [Fintype W] [Fintype Ch]

/-- The reduction for the scheme, counted. ω' carries the key pair, the key map and the coins,
and the N tweaks are uniform and independent of it. If the encoding is injective, ρ0 gives the
base key, no two tweaks give one key, and the adversary asks the hash at most q times and for
at most N tweaks, then  Pr[real wins] ≤ Pr[reduction wins] + q·N/|Rho|,  with both sides
multiplied by |Rho| · |Rho|^N · (number of oracles and ω'). -/
theorem scheme_real_le (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (ρ0 : Rho) (t : Ω' → M) (s : Ω' → L) (pk : Ω' → Rho → M)
    (s' : Ω' → Rho → L) (cs : Ω' → ℕ → L × M) (N q : ℕ)
    (a : Adv (M × Msg × W) Ch Rho (R × L × W) Msg Out)
    (win : (M × Msg × W → Ch) → Ω' × (Fin N → Rho) → Out × ℕ × List Msg → Prop)
    (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (hpk0 : ∀ ω, pk ω ρ0 = t ω) (hpk : ∀ ω, Function.Injective (pk ω))
    (hfit : a.fits N) (hq : a.asks q) :
    realWins (fun ω : Ω' × (Fin N → Rho) => schemeSys ch A p rt rnd enc (t ω.1) (s ω.1) ρ0 (pk ω.1)
        (s' ω.1) (str ρ0 N ω.2) (cs ω.1)) a win
        * (Fintype.card Rho * Fintype.card (Fin N → Rho))
      ≤ simWins (fun ω : Ω' × (Fin N → Rho) => schemeSys ch A p rt rnd enc (t ω.1) (s ω.1) ρ0
          (pk ω.1) (s' ω.1) (str ρ0 N ω.2) (cs ω.1)) N a win
          * (Fintype.card Rho * Fintype.card (Fin N → Rho))
        + q * N * Fintype.card Rho ^ N * allRuns (M × Msg × W) Ch (Ω' × (Fin N → Rho)) := by
  have h := scheme_until_bad ch A p rt rnd enc ρ0 (fun ω : Ω' × (Fin N → Rho) => t ω.1)
    (fun ω => s ω.1) (fun ω => pk ω.1) (fun ω => s' ω.1) (fun ω => str ρ0 N ω.2)
    (fun ω => cs ω.1) N a win henc (fun ω => hpk0 ω.1)
  refine h.fiber (fun ω => ⟨fun i _ j _ e => hpk ω.1 e, fun i _ e => hpk ω.1 (e.trans (hpk0 ω.1).symm)⟩) _ _ ?_
  intro H ω'
  exact bad_count ch A p rt rnd enc (t ω') (s ω') ρ0 (pk ω') (s' ω') (cs ω') H (hpk ω') N q a hfit hq

end counting

#print axioms bad_hit
#print axioms scheme_real_le
#print axioms bad_count
