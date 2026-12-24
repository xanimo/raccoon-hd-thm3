/-
The programmed game's forgery point, moved to the table of issued commitments.

In `progSys` a forgery's commitment is sent through the exchange for all N coins. In `runH` it
is sent through the table at the end of the run (`ptH`). The two differ only if the forgery's
commitment is one a later coin would give, which is a bad run of the adversary that asks its
forgery's point before it stops (`SA.fin`, `fin_nbad`). `prog_le_runT` is `prog_le_runH` with
the point moved, at the cost of (q+1)·m·N/|Coin|.
-/
import Ann

open Classical

variable {Kq W C Sg Msg Coin Out : Type}

/-- Asks the hash at its output's point before it stops. -/
def SA.fin (fκ : Out → Kq) (fwS : Out → W) : SA Kq W C Sg Msg Out → SA Kq W C Sg Msg Out
  | .done o => .hash (fκ o) (fwS o) fun _ => .done o
  | .hash κ w k => .hash κ w fun c => (k c).fin fκ fwS
  | .sign μ k => .sign μ fun o => (k o).fin fκ fwS

theorem SA.fin_fits (fκ : Out → Kq) (fwS : Out → W) (a : SA Kq W C Sg Msg Out) (m : ℕ)
    (h : a.fits m) : (a.fin fκ fwS).fits m := by
  induction a generalizing m with
  | done o => exact fun _ => trivial
  | hash κ w k ih => exact fun c => ih c m (h c)
  | sign μ k ih =>
    cases m with
    | zero => exact h.elim
    | succ m => exact fun o => ih o m (h o)

theorem SA.fin_asks (fκ : Out → Kq) (fwS : Out → W) (a : SA Kq W C Sg Msg Out) (q : ℕ)
    (h : a.asks q) : (a.fin fκ fwS).asks (q + 1) := by
  induction a generalizing q with
  | done o => exact fun _ => trivial
  | hash κ w k ih =>
    cases q with
    | zero => exact h.elim
    | succ q => exact fun c => ih c q (h c)
  | sign μ k ih => exact fun o => ih o q (h o)

/-- Outside its bad runs, the forgery's commitment goes to one point at the end and after all
N coins. -/
theorem fin_nbad (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ)
    (cs : ℕ → Coin) (H : Kq × (W ⊕ Fin N) → C) (fκ : Out → Kq) (fwS : Out → W)
    (a : SA Kq W C Sg Msg Out) (m n : ℕ) (M : List Msg) (hfit : a.fits m)
    (hb : ¬ badP (progSys key Wf sg N cs) N H ((a.fin fκ fwS).lift N) n n M) :
    swp (fun i => Wf (cs i)) N (runSimP (progSys key Wf sg N cs) H (a.lift N) n n M).2.1
        (.inl (fwS (runSimP (progSys key Wf sg N cs) H (a.lift N) n n M).1))
      = swp (fun i => Wf (cs i)) N N
        (.inl (fwS (runSimP (progSys key Wf sg N cs) H (a.lift N) n n M).1)) := by
  induction a generalizing m n M with
  | done o =>
    simp only [SA.fin, SA.lift, badP, or_false, not_not] at hb
    exact (Prod.mk.inj hb).2
  | hash κ w k ih =>
    simp only [SA.fin, SA.lift, badP, not_or] at hb
    exact ih _ m n M (hfit _) hb.2
  | sign μ k ih =>
    cases m with
    | zero => exact hfit.elim
    | succ m =>
      have e : runSimP (progSys key Wf sg N cs) H ((SA.sign μ k).lift N) n n M
          = runSimP (progSys key Wf sg N cs) H
            ((k (some ((progSys key Wf sg N cs).signS H () μ ((progSys key Wf sg N cs).cs n)))).lift
              N) (n + 1) (n + 1) (μ :: M) := by
        simp only [SA.lift, runSimP]
        exact if_pos trivial
      rw [e]
      refine ih _ m (n + 1) (μ :: M) (hfit _) fun hbad => hb ?_
      simp only [SA.fin, SA.lift, badP]
      exact Or.inr (Or.inl ⟨trivial, hbad⟩)

/-- With a commitment that is a function of the coins, the table holds the coins' commitments. -/
theorem runH_tab (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ) (w0 : W)
    (cs : ℕ → Coin) (H : Kq × (W ⊕ Fin N) → C) (a : SA Kq W C Sg Msg Out) (n : ℕ)
    (wc : ℕ → W) (M : List Msg) (hwc : ∀ i < n, wc i = Wf (cs i)) :
    ∀ i < (runH key (fun c _ => Wf c) sg N w0 cs H a n wc M).1.2.1,
      (runH key (fun c _ => Wf c) sg N w0 cs H a n wc M).2 i = Wf (cs i) := by
  induction a generalizing n wc M with
  | done o => exact hwc
  | hash κ w k ih =>
    simp only [runH]
    exact ih _ n wc M hwc
  | sign μ k ih =>
    simp only [runH]
    refine ih _ (n + 1) _ (μ :: M) fun i hi => ?_
    by_cases hin : i = n
    · rw [hin, Function.update_self]
    · rw [Function.update_of_ne hin]
      exact hwc i (by omega)

section counting
variable [Fintype Coin] {Ω' : Type} [Fintype Ω'] [Fintype Kq] [Fintype W] [Fintype C]

theorem prog_le_runT (key : Ω' → Msg → Kq) (Wf : Ω' → Coin → W) (sg : Ω' → Coin → C → Sg)
    (N m q : ℕ) (w0 : W) (c0 : Coin) (a : Ω' → SA Kq W C Sg Msg Out)
    (fκ : Ω' → Out → Kq) (fwS : Ω' → Out → W)
    (P : (Kq × (W ⊕ Fin N) → C) → Ω' × (Fin N → Coin) → Out × ℕ × List Msg
      → Kq × (W ⊕ Fin N) → Prop)
    (hm : ∀ ω w, (Finset.univ.filter fun c : Coin => Wf ω c = w).card ≤ m)
    (hfit : ∀ ω, (a ω).fits N) (hq : ∀ ω, (a ω).asks q) :
    (Finset.univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) =>
        P p.1 p.2 (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2)) p.1
            ((a p.2.1).lift N) 0 0 [])
          (fκ p.2.1 (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2)) p.1
              ((a p.2.1).lift N) 0 0 []).1,
            swp (fun i => Wf p.2.1 (str c0 N p.2.2 i)) N N
              (.inl (fwS p.2.1 (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N
                (str c0 N p.2.2)) p.1 ((a p.2.1).lift N) 0 0 []).1)))).card * Fintype.card Coin
      ≤ (Finset.univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) =>
          P p.1 p.2 (runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0 (str c0 N p.2.2)
              p.1 (a p.2.1) 0 (fun _ => w0) []).1
            (ptH N (fun r => fκ p.2.1 r.1.1) (fun r => fwS p.2.1 r.1.1)
              (runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0 (str c0 N p.2.2)
                p.1 (a p.2.1) 0 (fun _ => w0) []))).card * Fintype.card Coin
        + (N * m * N + (q + 1) * m * N) * Fintype.card Coin ^ N
          * (Fintype.card (Kq × (W ⊕ Fin N) → C) * Fintype.card Ω') := by
  let Bd1 : Finset ((Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin))) :=
    Finset.univ.filter fun p => ¬ ∀ i < N, ∀ j < N,
      Wf p.2.1 (str c0 N p.2.2 i) = Wf p.2.1 (str c0 N p.2.2 j) → i = j
  let Bd2 : Finset ((Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin))) :=
    Finset.univ.filter fun p => badP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N
      (str c0 N p.2.2)) N p.1 (((a p.2.1).fin (fκ p.2.1) (fwS p.2.1)).lift N) 0 0 []
  have hsub : (Finset.univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) =>
        P p.1 p.2 (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2)) p.1
            ((a p.2.1).lift N) 0 0 [])
          (fκ p.2.1 (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2)) p.1
              ((a p.2.1).lift N) 0 0 []).1,
            swp (fun i => Wf p.2.1 (str c0 N p.2.2 i)) N N
              (.inl (fwS p.2.1 (runSimP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N
                (str c0 N p.2.2)) p.1 ((a p.2.1).lift N) 0 0 []).1))))
      ⊆ (Finset.univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Ω' × (Fin N → Coin)) =>
          P p.1 p.2 (runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0 (str c0 N p.2.2)
              p.1 (a p.2.1) 0 (fun _ => w0) []).1
            (ptH N (fun r => fκ p.2.1 r.1.1) (fun r => fwS p.2.1 r.1.1)
              (runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0 (str c0 N p.2.2)
                p.1 (a p.2.1) 0 (fun _ => w0) []))) ∪ (Bd1 ∪ Bd2) := by
    intro p hp
    by_cases hd : ∀ i < N, ∀ j < N,
        Wf p.2.1 (str c0 N p.2.2 i) = Wf p.2.1 (str c0 N p.2.2 j) → i = j
    · by_cases hb : badP (progSys (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2)) N p.1
          (((a p.2.1).fin (fκ p.2.1) (fwS p.2.1)).lift N) 0 0 []
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hP := (Finset.mem_filter.mp hp).2
        have he := runH_eq (key p.2.1) (Wf p.2.1) (sg p.2.1) N w0 (str c0 N p.2.2) p.1 hd
          (a p.2.1) N 0 (fun _ => w0) [] (by omega) (hfit _)
          (fun i hi => absurd hi (Nat.not_lt_zero i))
        have hn := fin_nbad (key p.2.1) (Wf p.2.1) (sg p.2.1) N (str c0 N p.2.2) p.1
          (fκ p.2.1) (fwS p.2.1) (a p.2.1) N 0 [] (hfit _) hb
        have ht := runH_tab (key p.2.1) (Wf p.2.1) (sg p.2.1) N w0 (str c0 N p.2.2) p.1
          (a p.2.1) 0 (fun _ => w0) [] (fun i hi => absurd hi (Nat.not_lt_zero i))
        rw [he] at hP hn
        have hpt : ptH N (fun r => fκ p.2.1 r.1.1) (fun r => fwS p.2.1 r.1.1)
              (runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0 (str c0 N p.2.2)
                p.1 (a p.2.1) 0 (fun _ => w0) [])
            = (fκ p.2.1 (runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0
                  (str c0 N p.2.2) p.1 (a p.2.1) 0 (fun _ => w0) []).1.1,
                swp (fun i => Wf p.2.1 (str c0 N p.2.2 i)) N N
                  (.inl (fwS p.2.1 (runH (key p.2.1) (fun c _ => Wf p.2.1 c) (sg p.2.1) N w0
                    (str c0 N p.2.2) p.1 (a p.2.1) 0 (fun _ => w0) []).1.1))) := by
          unfold ptH
          refine Prod.ext rfl ?_
          simp only
          rw [← hn]
          exact swp_inl_congr _ _ N _ _ _ (firstIdx_congr _ _ _ ht _)
        rw [hpt]
        exact hP
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩))
  have hBd1 : Bd1.card * Fintype.card Coin
      ≤ N * m * N * Fintype.card Coin ^ N
        * (Fintype.card (Kq × (W ⊕ Fin N) → C) * Fintype.card Ω') := by
    have e : Bd1.card = ∑ H : Kq × (W ⊕ Fin N) → C, ∑ ω : Ω',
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
  have hBd2 : Bd2.card * Fintype.card Coin
      ≤ (q + 1) * m * N * Fintype.card Coin ^ N
        * (Fintype.card (Kq × (W ⊕ Fin N) → C) * Fintype.card Ω') := by
    have e : Bd2.card = ∑ H : Kq × (W ⊕ Fin N) → C, ∑ ω : Ω',
        (Finset.univ.filter fun f : Fin N → Coin =>
          badP (progSys (key ω) (Wf ω) (sg ω) N (str c0 N f)) N H
            (((a ω).fin (fκ ω) (fwS ω)).lift N) 0 0 []).card := by
      rw [card_filter_fst]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [card_filter_fst]
    rw [e, Finset.sum_mul]
    calc _ ≤ ∑ _H : Kq × (W ⊕ Fin N) → C, ∑ _ω : Ω',
          (q + 1) * m * N * Fintype.card Coin ^ N := by
          refine Finset.sum_le_sum fun H _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ω _ => bad_countP (key ω) (Wf ω) (sg ω) N c0 H m (hm ω)
            (q + 1) _ (SA.fin_fits _ _ _ N (hfit ω)) (SA.fin_asks _ _ _ q (hq ω))
      _ = _ := by simp; ring
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h3 := Nat.mul_le_mul_right (Fintype.card Coin) hc
  rw [add_mul, add_mul] at h3
  refine le_trans h3 ?_
  rw [add_mul (N * m * N), add_mul (N * m * N * _)]
  omega

end counting

#print axioms fin_nbad
#print axioms prog_le_runT
