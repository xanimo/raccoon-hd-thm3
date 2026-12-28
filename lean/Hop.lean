/-
The programmed game in a form the Hint-MLWE step can change.

`runH` is the programmed base game (it returns the run's end and the table of commitments) with a signer whose commitment may depend on the
challenge: signature n takes its challenge c at the dummy point n, then its commitment
Wh coin c is entered in the table hash queries are sent through. `runH_eq`: with a commitment
that does not depend on the challenge and no two of the N coins on one commitment it is
`runSimP` of `progSys`. `comm_col_count` bounds the coins with two on one commitment by
N²·m/|Coin|, and `prog_le_runH` is the two as a count.

`hintRun u` is `runH` with key u and the signer that works from the hint
(c, c·s + r, c·e + e₂) alone. `hintRun_real`: at u = t = A s + e it is `runH` with the base
signer. The two worlds of Hint-MLWE are `hintRun t` and `hintRun u` for uniform u.
-/
import Hint

open Classical

variable {Kq W C Sg Msg Coin Out : Type}

theorem firstIdx_of_inj (wc : ℕ → W) (N n : ℕ) (hn : n < N)
    (hd : ∀ i < N, ∀ j < N, wc i = wc j → i = j) : firstIdx wc N (wc n) = some n := by
  unfold firstIdx
  have he : ∃ i, i < N ∧ wc i = wc n := ⟨n, hn, rfl⟩
  rw [dif_pos he]
  exact congrArg some (hd _ (Nat.find_spec he).1 n hn (Nat.find_spec he).2)

/-- The dummy point of signature n. -/
def dpt (N : ℕ) (w0 : W) (n : ℕ) : W ⊕ Fin N := if h : n < N then .inr ⟨n, h⟩ else .inl w0

/-- The programmed game with a commitment that may depend on the challenge. The state is the
number of signatures, the commitments so far and the messages asked. -/
noncomputable def runH (key : Msg → Kq) (Wh : Coin → C → W) (sgh : Coin → C → Sg) (N : ℕ)
    (w0 : W) (cs : ℕ → Coin) (H : Kq × (W ⊕ Fin N) → C) :
    SA Kq W C Sg Msg Out → ℕ → (ℕ → W) → List Msg → (Out × ℕ × List Msg) × (ℕ → W)
  | .done o, n, wc, M => ((o, n, M), wc)
  | .hash κ w k, n, wc, M =>
    runH key Wh sgh N w0 cs H (k (H (κ, swp wc N n (.inl w)))) n wc M
  | .sign μ k, n, wc, M =>
    runH key Wh sgh N w0 cs H (k (some (sgh (cs n) (H (key μ, dpt N w0 n))))) (n + 1)
      (Function.update wc n (Wh (cs n) (H (key μ, dpt N w0 n)))) (μ :: M)

theorem runH_eq (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ) (w0 : W)
    (cs : ℕ → Coin) (H : Kq × (W ⊕ Fin N) → C)
    (hd : ∀ i < N, ∀ j < N, Wf (cs i) = Wf (cs j) → i = j)
    (a : SA Kq W C Sg Msg Out) (m n : ℕ) (wc : ℕ → W) (M : List Msg) (hN : n + m ≤ N)
    (hfit : a.fits m) (hwc : ∀ i < n, wc i = Wf (cs i)) :
    runSimP (progSys key Wf sg N cs) H (a.lift N) n n M
      = (runH key (fun c _ => Wf c) sg N w0 cs H a n wc M).1 := by
  induction a generalizing m n wc M with
  | done o => rfl
  | hash κ w k ih =>
    simp only [SA.lift, runSimP, runH]
    have e : (progSys key Wf sg N cs).φ n (κ, Sum.inl w) = (κ, swp wc N n (.inl w)) := by
      simp only [progSys]
      rw [swp_inl_congr _ wc N n n w
        (firstIdx_congr _ _ n (fun i hi => (hwc i hi).symm) w)]
    rw [e]
    exact ih _ m n wc M hN (hfit _) hwc
  | sign μ k ih =>
    cases m with
    | zero => exact hfit.elim
    | succ m =>
      have hn : n < N := by omega
      simp only [SA.lift, runSimP, runH]
      refine Eq.trans (if_pos trivial) ?_
      have e : (progSys key Wf sg N cs).signS H () μ ((progSys key Wf sg N cs).cs n)
          = sg (cs n) (H (key μ, dpt N w0 n)) := by
        simp only [progSys, swp, firstIdx_of_inj (fun i => Wf (cs i)) N n hn hd, dpt,
          dif_pos hn]
      rw [e]
      refine ih _ m (n + 1) _ (μ :: M) (by omega) (hfit _) fun i hi => ?_
      by_cases hin : i = n
      · rw [hin, Function.update_self]
      · rw [Function.update_of_ne hin]
        exact hwc i (by omega)

section collisions
variable [Fintype Coin]

/-- Coins with two of the N on one commitment: at most N²·m/|Coin| of them. -/
theorem comm_col_count (Wf : Coin → W) (m : ℕ)
    (hm : ∀ w, (Finset.univ.filter fun c : Coin => Wf c = w).card ≤ m) (c0 : Coin) (N : ℕ) :
    (Finset.univ.filter fun f : Fin N → Coin =>
        ¬ ∀ i < N, ∀ j < N, Wf (str c0 N f i) = Wf (str c0 N f j) → i = j).card
        * Fintype.card Coin
      ≤ N * m * N * Fintype.card Coin ^ N := by
  let rel : Coin → Finset Coin := fun x => Finset.univ.filter fun y => Wf y = Wf x
  have hrel : ∀ x, (rel x).card ≤ m := fun x => hm (Wf x)
  have hstr : ∀ (f : Fin N → Coin) (i : ℕ) (hi : i < N), str c0 N f i = f ⟨i, hi⟩ := by
    intro f i hi; simp [str, hi]
  have hsub : (Finset.univ.filter fun f : Fin N → Coin =>
        ¬ ∀ i < N, ∀ j < N, Wf (str c0 N f i) = Wf (str c0 N f j) → i = j)
      ⊆ Finset.univ.filter fun f : Fin N → Coin => (colG rel N).hit N f := by
    intro f hf
    have hd := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    push Not at hd
    obtain ⟨i, hi, j, hj, he, hne⟩ := hd
    rw [hstr f i hi, hstr f j hj] at he
    apply colG_hit
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩⟩
    · exact absurd heq hne
    · exact ⟨⟨j, hj⟩, ⟨i, hi⟩, hgt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  calc _ ≤ (Finset.univ.filter fun f : Fin N → Coin => (colG rel N).hit N f).card
        * Fintype.card Coin := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (colG rel N).cost * N * Fintype.card Coin ^ N := by
        convert adaptive_guess (colG rel N) N
    _ ≤ N * m * N * Fintype.card Coin ^ N :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (colG_cost rel m hrel N))

variable {Ω' : Type} [Fintype Ω'] [Fintype Kq] [Fintype W] [Fintype C]

/-- The programmed game against `runH`, counted over the oracle, ω' and N uniform coins. -/
theorem prog_le_runH (key : Ω' → Msg → Kq) (Wf : Ω' → Coin → W) (sg : Ω' → Coin → C → Sg)
    (N m : ℕ) (w0 : W) (c0 : Coin) (a : Ω' → SA Kq W C Sg Msg Out)
    (P : (Kq × (W ⊕ Fin N) → C) → Ω' × (Fin N → Coin) → Out × ℕ × List Msg → Prop)
    (hm : ∀ ω w, (Finset.univ.filter fun c : Coin => Wf ω c = w).card ≤ m)
    (hfit : ∀ ω, (a ω).fits N) :
    (Finset.univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) =>
        P p.1 p.2 (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2)) p.1
          ((a p.2.1).lift N) 0 0 [])).card * Fintype.card Coin
      ≤ (Finset.univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) =>
          P p.1 p.2 ((runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0 (str c0 N p.2.2)
            p.1 (a p.2.1) 0 (fun _ => w0) []).1)).card * Fintype.card Coin
        + N * m * N * Fintype.card Coin ^ N
          * (Fintype.card (Kq × (W ⊕ Fin N) → C) * Fintype.card Ω') := by
  let Bd : Finset ((Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin))) :=
    Finset.univ.filter fun p => ¬ ∀ i < N, ∀ j < N,
      Wf p.2.1 (str c0 N p.2.2 i) = Wf p.2.1 (str c0 N p.2.2 j) → i = j
  have hsub : (Finset.univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) =>
        P p.1 p.2 (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2)) p.1
          ((a p.2.1).lift N) 0 0 []))
      ⊆ (Finset.univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) =>
          P p.1 p.2 ((runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0 (str c0 N p.2.2)
            p.1 (a p.2.1) 0 (fun _ => w0) []).1)) ∪ Bd := by
    intro p hp
    by_cases hd : ∀ i < N, ∀ j < N,
        Wf p.2.1 (str c0 N p.2.2 i) = Wf p.2.1 (str c0 N p.2.2 j) → i = j
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [← runH_eq (key p.2.1) (Wf p.2.1) (sg p.2.1) N w0 (str c0 N p.2.2) p.1 hd (a p.2.1) N 0
        (fun _ => w0) [] (by omega) (hfit _) (fun i hi => absurd hi (Nat.not_lt_zero i))]
      exact (Finset.mem_filter.mp hp).2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  have hBd : Bd.card * Fintype.card Coin
      ≤ N * m * N * Fintype.card Coin ^ N
        * (Fintype.card (Kq × (W ⊕ Fin N) → C) * Fintype.card Ω') := by
    have e : Bd.card = ∑ H : Kq × (W ⊕ Fin N) → C, ∑ ω : Ω',
        (Finset.univ.filter fun f : Fin N → Coin => ¬ ∀ i < N, ∀ j < N,
          Wf ω (str c0 N f i) = Wf ω (str c0 N f j) → i = j).card := by
      rw [card_filter_fst]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [card_filter_fst]
    rw [e, Finset.sum_mul]
    calc _ ≤ ∑ _H : Kq × (W ⊕ Fin N) → C, ∑ _ω : Ω', N * m * N * Fintype.card Coin ^ N := by
          refine Finset.sum_le_sum fun H _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ω _ => comm_col_count (Wf ω) m (hm ω) c0 N
      _ = _ := by simp; ring
  calc _ ≤ ((Finset.univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) =>
          P p.1 p.2 ((runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0 (str c0 N p.2.2)
            p.1 (a p.2.1) 0 (fun _ => w0) []).1)).card + Bd.card) * Fintype.card Coin :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left hBd _

end collisions

section hint
variable {R L M Ch : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The programmed game with key u and a hint oracle: signature n asks the oracle once, at its
coin and its challenge, and uses nothing else of the secret. -/
noncomputable def hintGame (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (hint : Coin → Ch → L × M) (N : ℕ) (w0 : W) (cs : ℕ → Coin) (u : M)
    (H : (M × Msg) × (W ⊕ Fin N) → Ch) (a : SA (M × Msg) W Ch (R × L × W) Msg Out) :
    (Out × ℕ × List Msg) × (ℕ → W) :=
  runH (fun μ => (u, μ))
    (fun c x => rnd (A (hint c x).1 - ch x • u + (hint c x).2))
    (fun c x => hintSg A p rt rnd u (ch x) (hint c x).1 (hint c x).2)
    N w0 cs H a 0 (fun _ => w0) []

/-- The hint of Hint-MLWE on the secret (s, e) with coins γ c and challenge x. -/
def hintOf (ch : Ch → R) (s : L) (e : M) (γ : Coin → L × M) (c : Coin) (x : Ch) : L × M :=
  (ch x • s + (γ c).1, ch x • e + (γ c).2)

/-- The programmed game with key u, signed from hints on (s, e) alone. -/
noncomputable def hintRun (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (s : L) (e : M) (γ : Coin → L × M) (N : ℕ) (w0 : W) (cs : ℕ → Coin) (u : M)
    (H : (M × Msg) × (W ⊕ Fin N) → Ch) (a : SA (M × Msg) W Ch (R × L × W) Msg Out) :
    (Out × ℕ × List Msg) × (ℕ → W) :=
  hintGame ch A p rt rnd (hintOf ch s e γ) N w0 cs u H a

/-- With the real key it is the programmed game with the base signer. -/
theorem hintRun_real (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (s : L) (e : M) (γ : Coin → L × M) (N : ℕ) (w0 : W) (cs : ℕ → Coin) (t : M)
    (hkey : t = A s + e) (H : (M × Msg) × (W ⊕ Fin N) → Ch)
    (a : SA (M × Msg) W Ch (R × L × W) Msg Out) :
    hintRun ch A p rt rnd s e γ N w0 cs t H a
      = runH (fun μ => (t, μ)) (fun c _ => rnd (A (γ c).1 + (γ c).2))
          (fun c => baseSg ch A p rt rnd t s (γ c)) N w0 cs H a 0 (fun _ => w0) [] := by
  have e1 : (fun (c : Coin) (x : Ch) =>
      rnd (A (ch x • s + (γ c).1) - ch x • t + (ch x • e + (γ c).2)))
      = fun c _ => rnd (A (γ c).1 + (γ c).2) := by
    funext c x
    congr 1
    rw [hkey, map_add, map_smul, smul_add]
    abel
  have e2 : (fun (c : Coin) (x : Ch) =>
      hintSg A p rt rnd t (ch x) (ch x • s + (γ c).1) (ch x • e + (γ c).2))
      = fun c => baseSg ch A p rt rnd t s (γ c) := by
    funext c x
    exact (baseSg_hint ch A p rt rnd t s e hkey (γ c).1 (γ c).2 x).symm
  unfold hintRun hintGame
  simp only [hintOf]
  rw [e1, e2]

end hint

#print axioms runH_eq
#print axioms prog_le_runH
#print axioms hintRun_real
