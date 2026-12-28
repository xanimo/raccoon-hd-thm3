/-
Programming the oracle for the signer, as an instance of `Game.until_bad`.

A signature's challenge is the hash at (κ, w) with w the commitment its coins give. The
commitment slot is widened to W ⊕ Fin N, and after n signatures `swp` exchanges the commitment
of signature j < n with the dummy j. The reduction's oracle H answers a query through the
exchange, so the challenge of signature j is H(κ, dummy j), a value no query reaches before
that signature is made. `prog_real_le`:
  Pr[real wins] ≤ Pr[wins with the signer's challenges drawn at dummy points] + q·m·N/|Coin|
for an adversary that asks the hash q times and for N signatures, with coins uniform and m
the most coins that give one commitment.
-/
import Bad
import Flat

open Classical

variable {Kq W C Sg Msg Coin Out : Type}

/-- The least i < n whose commitment is w. -/
noncomputable def firstIdx (wc : ℕ → W) (n : ℕ) (w : W) : Option ℕ :=
  if h : ∃ i, i < n ∧ wc i = w then some (Nat.find h) else none

theorem firstIdx_some (wc : ℕ → W) (n : ℕ) (w : W) (i : ℕ) (h : firstIdx wc n w = some i) :
    i < n ∧ wc i = w := by
  unfold firstIdx at h
  by_cases he : ∃ i, i < n ∧ wc i = w
  · rw [dif_pos he] at h
    rw [← Option.some.inj h]
    exact Nat.find_spec he
  · rw [dif_neg he] at h
    exact absurd h (by simp)

theorem firstIdx_stable (wc : ℕ → W) (n N : ℕ) (hn : n ≤ N) (w : W) (i : ℕ) (hi : i < n)
    (hw : wc i = w) : firstIdx wc n w = firstIdx wc N w := by
  unfold firstIdx
  have he : ∃ i, i < n ∧ wc i = w := ⟨i, hi, hw⟩
  have heN : ∃ i, i < N ∧ wc i = w := ⟨i, lt_of_lt_of_le hi hn, hw⟩
  rw [dif_pos he, dif_pos heN]
  have h1 : Nat.find heN ≤ Nat.find he :=
    Nat.find_min' heN ⟨lt_of_lt_of_le (Nat.find_spec he).1 hn, (Nat.find_spec he).2⟩
  have h2 : Nat.find he ≤ Nat.find heN :=
    Nat.find_min' he ⟨lt_of_le_of_lt h1 (Nat.find_spec he).1, (Nat.find_spec heN).2⟩
  rw [le_antisymm h2 h1]

theorem firstIdx_change (wc : ℕ → W) (n N : ℕ) (hn : n ≤ N) (w : W)
    (h : firstIdx wc n w ≠ firstIdx wc N w) : ∃ i, n ≤ i ∧ i < N ∧ wc i = w := by
  by_cases he : ∃ i, i < n ∧ wc i = w
  · obtain ⟨i, hi, hw⟩ := he
    exact absurd (firstIdx_stable wc n N hn w i hi hw) h
  · have hnone : firstIdx wc n w = none := by unfold firstIdx; rw [dif_neg he]
    rw [hnone] at h
    cases hN : firstIdx wc N w with
    | none => exact absurd hN.symm h
    | some i =>
      obtain ⟨hi, hw⟩ := firstIdx_some wc N w i hN
      refine ⟨i, ?_, hi, hw⟩
      by_contra hlt
      exact he ⟨i, not_le.mp hlt, hw⟩

theorem firstIdx_congr (wc wc' : ℕ → W) (n : ℕ) (h : ∀ i < n, wc i = wc' i) (w : W) :
    firstIdx wc n w = firstIdx wc' n w := by
  unfold firstIdx
  by_cases he : ∃ i, i < n ∧ wc i = w
  · have he' : ∃ i, i < n ∧ wc' i = w := by
      obtain ⟨i, hi, hp⟩ := he
      exact ⟨i, hi, by rw [← h i hi]; exact hp⟩
    rw [dif_pos he, dif_pos he']
    have h1 : Nat.find he' ≤ Nat.find he := Nat.find_min' he'
      ⟨(Nat.find_spec he).1, by rw [← h _ (Nat.find_spec he).1]; exact (Nat.find_spec he).2⟩
    have h2 : Nat.find he ≤ Nat.find he' := Nat.find_min' he
      ⟨(Nat.find_spec he').1, by rw [h _ (Nat.find_spec he').1]; exact (Nat.find_spec he').2⟩
    rw [le_antisymm h2 h1]
  · have he' : ¬ ∃ i, i < n ∧ wc' i = w := by
      rintro ⟨i, hi, hp⟩
      exact he ⟨i, hi, by rw [h i hi]; exact hp⟩
    rw [dif_neg he, dif_neg he']

/-- Exchanges each of the first n commitments with its dummy. -/
noncomputable def swp (wc : ℕ → W) (N n : ℕ) : W ⊕ Fin N → W ⊕ Fin N
  | .inl w =>
    match firstIdx wc n w with
    | some i => if hi : i < N then .inr ⟨i, hi⟩ else .inl w
    | none => .inl w
  | .inr j => if firstIdx wc n (wc j) = some j.val then .inl (wc j) else .inr j

theorem swp_inl_congr (wc wc' : ℕ → W) (N n n' : ℕ) (w : W)
    (h : firstIdx wc n w = firstIdx wc' n' w) :
    swp wc N n (.inl w) = swp wc' N n' (.inl w) := by
  simp only [swp, h]

theorem swp_involutive (wc : ℕ → W) (N n : ℕ) : Function.Involutive (swp wc N n) := by
  intro x
  cases x with
  | inl w =>
    cases h : firstIdx wc n w with
    | none =>
      have e : swp wc N n (.inl w) = .inl w := by simp only [swp, h]
      rw [e, e]
    | some i =>
      by_cases hi : i < N
      · have e : swp wc N n (.inl w) = .inr ⟨i, hi⟩ := by simp only [swp, h, dif_pos hi]
        have hw := (firstIdx_some wc n w i h).2
        rw [e]
        simp only [swp]
        rw [hw, if_pos h]
      · have e : swp wc N n (.inl w) = .inl w := by simp only [swp, h, dif_neg hi]
        rw [e, e]
  | inr j =>
    by_cases h : firstIdx wc n (wc j) = some j.val
    · have e : swp wc N n (.inr j) = .inl (wc j) := by simp only [swp, if_pos h]
      rw [e]
      simp only [swp, h, dif_pos j.2]
    · have e : swp wc N n (.inr j) = .inr j := by simp only [swp, if_neg h]
      rw [e, e]

/-- The game's system: the real signer hashes its commitment, the reduction's hashes the
dummy of the first signature with that commitment. -/
noncomputable def progSys (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ)
    (cs : ℕ → Coin) : SysP (Kq × (W ⊕ Fin N)) C Unit Sg Msg Coin where
  ρs := fun _ => ()
  cs := cs
  issued := fun _ _ => True
  φ n := fun x => (x.1, swp (fun i => Wf (cs i)) N n x.2)
  signR G _ μ c := sg c (G (key μ, .inl (Wf c)))
  signS H _ μ c := sg c (H (key μ, swp (fun i => Wf (cs i)) N N (.inl (Wf c))))

/-- An adversary against the base signer: it stops, asks the hash at (κ, w), or asks for a
signature. -/
inductive SA (Kq W C Sg Msg Out : Type) : Type
  | done : Out → SA Kq W C Sg Msg Out
  | hash : Kq → W → (C → SA Kq W C Sg Msg Out) → SA Kq W C Sg Msg Out
  | sign : Msg → (Option Sg → SA Kq W C Sg Msg Out) → SA Kq W C Sg Msg Out

/-- As an adversary of `Game`, with the signature counter stepped before each signature. -/
def SA.lift (N : ℕ) : SA Kq W C Sg Msg Out → AdvP (Kq × (W ⊕ Fin N)) C Unit Sg Msg Out
  | .done o => .done o
  | .hash κ w k => .hash (κ, .inl w) fun c => (k c).lift N
  | .sign μ k => .rand fun _ => .sign μ () fun o => (k o).lift N

/-- At most m signatures on any path. -/
def SA.fits : SA Kq W C Sg Msg Out → ℕ → Prop
  | .done _, _ => True
  | .hash _ _ k, m => ∀ c, (k c).fits m
  | .sign _ _, 0 => False
  | .sign _ k, m + 1 => ∀ o, (k o).fits m

/-- At most q hash queries on any path. -/
def SA.asks : SA Kq W C Sg Msg Out → ℕ → Prop
  | .done _, _ => True
  | .hash _ _ _, 0 => False
  | .hash _ _ k, q + 1 => ∀ c, (k c).asks q
  | .sign _ k, q => ∀ o, (k o).asks q

section guessing
variable [Fintype Coin]

/-- The adversary as a guesser of coins, given the oracle: a hash query at w names the coins
that give w, a signature takes the next coin. -/
noncomputable def toP (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ)
    (H : Kq × (W ⊕ Fin N) → C) : SA Kq W C Sg Msg Out → (ℕ → Coin) → ℕ → Guesser Coin
  | .done _, _, _ => .done
  | .hash κ w k, pre, n =>
    .guess (Finset.univ.filter fun c => Wf c = w)
      (toP key Wf sg N H (k (H (κ, swp (fun i => Wf (pre i)) N n (.inl w)))) pre n)
  | .sign μ k, pre, n =>
    .next fun c => toP key Wf sg N H
      (k (some (sg c (H (key μ, swp (fun i => Wf (Function.update pre n c i)) N (n + 1)
        (.inl (Wf c))))))) (Function.update pre n c) (n + 1)

theorem bad_hitP (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ)
    (cs : ℕ → Coin) (H : Kq × (W ⊕ Fin N) → C) (a : SA Kq W C Sg Msg Out) (m n : ℕ)
    (Ms : List Msg) (pre : ℕ → Coin) (hN : n + m = N) (hpre : ∀ i < n, pre i = cs i)
    (hfit : a.fits m) (hb : badP (progSys key Wf sg N cs) N H (a.lift N) n n Ms) :
    (toP key Wf sg N H a pre n).hit m (fun i : Fin m => cs (n + i)) := by
  induction a generalizing m n Ms pre with
  | done o => exact hb.elim
  | hash κ w k ih =>
    simp only [toP, Guesser.hit]
    simp only [SA.lift, badP] at hb
    have hcong : firstIdx (fun i => Wf (cs i)) n w = firstIdx (fun i => Wf (pre i)) n w :=
      firstIdx_congr _ _ n (fun i hi => by rw [hpre i hi]) w
    rcases hb with hb | hb
    · left
      have hne : firstIdx (fun i => Wf (cs i)) n w ≠ firstIdx (fun i => Wf (cs i)) N w := by
        intro e
        apply hb
        simp only [progSys, swp_inl_congr _ _ N n N w e]
      obtain ⟨i, hni, hiN, hp⟩ := firstIdx_change _ n N (by omega) w hne
      refine ⟨⟨i - n, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show n + (i - n) = i by omega]
      exact hp
    · right
      have hφ : (progSys key Wf sg N cs).φ n (κ, Sum.inl w)
          = (κ, swp (fun i => Wf (pre i)) N n (.inl w)) := by
        simp only [progSys, swp_inl_congr _ _ N n n w hcong]
      rw [hφ] at hb
      exact ih _ m n Ms pre hN hpre (hfit _) hb
  | sign μ k ih =>
    cases m with
    | zero => exact hfit.elim
    | succ m =>
      simp only [toP, Guesser.hit]
      simp only [SA.lift, badP] at hb
      rcases hb with hb | hb
      · omega
      rcases hb with ⟨_, hb⟩ | ⟨hni, _⟩
      swap
      · exact absurd trivial hni
      have h0 : cs (n + ((0 : Fin (m + 1)) : ℕ)) = cs n := by simp
      have ht : Fin.tail (fun i : Fin (m + 1) => cs (n + i)) = fun i : Fin m => cs (n + 1 + i) := by
        funext i
        simp only [Fin.tail, Fin.val_succ]
        congr 1
        omega
      rw [h0, ht]
      have hpre' : ∀ i < n + 1, Function.update pre n (cs n) i = cs i := by
        intro i hi
        by_cases hin : i = n
        · rw [hin, Function.update_self]
        · rw [Function.update_of_ne hin]
          exact hpre i (by omega)
      have hs : (progSys key Wf sg N cs).signS H () μ ((progSys key Wf sg N cs).cs n)
          = sg (cs n) (H (key μ, swp (fun i => Wf (Function.update pre n (cs n) i)) N (n + 1)
            (.inl (Wf (cs n))))) := by
        simp only [progSys]
        have e1 : firstIdx (fun i => Wf (cs i)) N (Wf (cs n))
            = firstIdx (fun i => Wf (cs i)) (n + 1) (Wf (cs n)) :=
          (firstIdx_stable _ (n + 1) N (by omega) _ n (Nat.lt_succ_self n) rfl).symm
        have e2 : firstIdx (fun i => Wf (cs i)) (n + 1) (Wf (cs n))
            = firstIdx (fun i => Wf (Function.update pre n (cs n) i)) (n + 1) (Wf (cs n)) :=
          firstIdx_congr _ _ (n + 1) (fun i hi => by rw [hpre' i hi]) _
        rw [swp_inl_congr _ _ N N (n + 1) _ (e1.trans e2)]
      rw [hs] at hb
      exact ih _ m (n + 1) (μ :: Ms) _ (by omega) hpre' (hfit _) hb

theorem toP_cost (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ)
    (H : Kq × (W ⊕ Fin N) → C) (m : ℕ)
    (hm : ∀ w, (Finset.univ.filter fun c : Coin => Wf c = w).card ≤ m)
    (a : SA Kq W C Sg Msg Out) (q : ℕ) (pre : ℕ → Coin) (n : ℕ) (hq : a.asks q) :
    (toP key Wf sg N H a pre n).cost ≤ q * m := by
  induction a generalizing q pre n with
  | done o => simp [toP, Guesser.cost]
  | hash κ w k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      simp only [toP, Guesser.cost]
      have h1 := hm w
      have h2 := ih (H (κ, swp (fun i => Wf (pre i)) N n (.inl w))) q pre n (hq _)
      have h3 : (q + 1) * m = q * m + m := by ring
      omega
  | sign μ k ih =>
    simp only [toP, Guesser.cost]
    exact Finset.sup_le fun c _ => ih _ q _ _ (hq _)

/-- The bad runs over N uniform coins: at most q·m·N/|Coin| of them. -/
theorem bad_countP (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ) (c0 : Coin)
    (H : Kq × (W ⊕ Fin N) → C) (m : ℕ)
    (hm : ∀ w, (Finset.univ.filter fun c : Coin => Wf c = w).card ≤ m) (q : ℕ)
    (a : SA Kq W C Sg Msg Out) (hfit : a.fits N) (hq : a.asks q) :
    (Finset.univ.filter fun f : Fin N → Coin =>
        badP (progSys key Wf sg N (str c0 N f)) N H (a.lift N) 0 0 []).card * Fintype.card Coin
      ≤ q * m * N * Fintype.card Coin ^ N := by
  let G := toP key Wf sg N H a (fun _ => c0) 0
  have hsub : (Finset.univ.filter fun f : Fin N → Coin =>
        badP (progSys key Wf sg N (str c0 N f)) N H (a.lift N) 0 0 [])
      ⊆ Finset.univ.filter fun f : Fin N → Coin => G.hit N f := by
    intro f hf
    have hb := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := bad_hitP key Wf sg N (str c0 N f) H a N 0 [] (fun _ => c0) (by omega)
      (fun i hi => absurd hi (Nat.not_lt_zero i)) hfit hb
    have e : (fun i : Fin N => str c0 N f (0 + i)) = f := by
      funext i
      simp [str]
    rw [e] at this
    exact this
  calc _ ≤ (Finset.univ.filter fun f : Fin N → Coin => G.hit N f).card * Fintype.card Coin :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ G.cost * N * Fintype.card Coin ^ N := by convert adaptive_guess G N
    _ ≤ q * m * N * Fintype.card Coin ^ N :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (toP_cost key Wf sg N H m hm a q _ 0 hq))

end guessing

section counting
variable {Ω' : Type} [Fintype Ω'] [Fintype Coin] [Fintype Kq] [Fintype W] [Fintype C]

/-- Programming, counted. ω' carries the key, and the N coins are uniform and independent of
it. The win is any property of the oracle, ω and the run's end. -/
theorem prog_real_le (key : Ω' → Msg → Kq) (Wf : Ω' → Coin → W) (sg : Ω' → Coin → C → Sg)
    (N q m : ℕ) (c0 : Coin) (a : SA Kq W C Sg Msg Out)
    (win : (Kq × (W ⊕ Fin N) → C) → Ω' × (Fin N → Coin) → Out × ℕ × List Msg → Prop)
    (hm : ∀ ω w, (Finset.univ.filter fun c : Coin => Wf ω c = w).card ≤ m)
    (hfit : a.fits N) (hq : a.asks q) :
    realWinsP (fun ω : Ω' × (Fin N → Coin) => progSys (key ω.1) (Wf ω.1) (sg ω.1) N
        (str c0 N ω.2)) (a.lift N) win * (Fintype.card Coin * Fintype.card (Fin N → Coin))
      ≤ simWinsP (fun ω : Ω' × (Fin N → Coin) => progSys (key ω.1) (Wf ω.1) (sg ω.1) N
          (str c0 N ω.2)) N (a.lift N) win * (Fintype.card Coin * Fintype.card (Fin N → Coin))
        + q * m * N * Fintype.card Coin ^ N
          * allRuns (Kq × (W ⊕ Fin N)) C (Ω' × (Fin N → Coin)) := by
  have h : UntilBadP' (fun ω : Ω' × (Fin N → Coin) => progSys (key ω.1) (Wf ω.1) (sg ω.1) N
      (str c0 N ω.2)) N (a.lift N) win (fun _ => True) :=
    (until_badP _ N (a.lift N) win _ fun ω _ H n _ ρ _ μ c => rfl).of_injective fun ω => by
      intro x y e
      simp only [progSys, Prod.mk.injEq] at e
      exact Prod.ext e.1 ((swp_involutive _ N N).injective e.2)
  exact h.fiber (fun _ => trivial) _ _ fun H ω' =>
    bad_countP (key ω') (Wf ω') (sg ω') N c0 H m (hm ω') q a hfit hq

end counting

#print axioms swp_involutive
#print axioms bad_hitP
#print axioms prog_real_le
