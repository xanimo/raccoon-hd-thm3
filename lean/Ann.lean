/-
The forking count for the hint-form game.

In `runH` the forgery's hash point is taken from the table of commitments at the end of the
run (`ptH`), so it is not a function of the forgery alone. `bH` is the game as a hash-only
algorithm that asks that point before it stops and asks no point twice, with each query
carrying a commitment: its own for a hash query and for the last one, and w0 for a signer's.
`bH_erase`: without the commitments it is `toHAh` with `HA.final` and `HA.memo`.
`bH_ann`: in a run whose forgery is on a key no signature was made for, the query at the
forgery's point carries the forgery's commitment. So that query, which two forked runs share,
fixes the commitment, and `fork_countG` applies.
`runH_acc`: the runs of `runH` over a uniform oracle that end in a fresh short vector are, as
a fraction, at most the runs of `bH` over q + N + 1 uniform answers that win at a query.
`runH_fork`: acc ≤ (q+N+1)/|C| + √((q+N+1)·ext) for those.
-/
import CompH
import ForkG

open Finset Classical

set_option linter.unusedSectionVars false

variable {Q Q' C Out : Type}

/-- The same algorithm with f of its queries. -/
def HA.mapQ (f : Q → Q') : HA Q C Out → HA Q' C Out
  | .done o => .done o
  | .ask x k => .ask (f x) fun c => (k c).mapQ f

theorem HA.mapQ_out (f : Q → Q') (a : HA Q C Out) (h : ℕ → C) : (a.mapQ f).out h = a.out h := by
  induction a generalizing h with
  | done o => rfl
  | ask x k ih => simp only [HA.mapQ, HA.out, ih]

theorem HA.mapQ_query (f : Q → Q') (a : HA Q C Out) (h : ℕ → C) (n : ℕ) :
    (a.mapQ f).query h n = (a.query h n).map f := by
  induction a generalizing h n with
  | done o => rfl
  | ask x k ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [HA.mapQ, HA.query, ih]

variable {Kq W Sg Msg Coin : Type}

theorem swp_cases (tb : ℕ → W) (N m : ℕ) (v : W) :
    swp tb N m (.inl v) = .inl v ∨
      ∃ j, ∃ hj : j < N, swp tb N m (.inl v) = .inr ⟨j, hj⟩ ∧ j < m ∧ tb j = v := by
  cases hf : firstIdx tb m v with
  | none => left; simp only [swp, hf]
  | some j =>
    by_cases hj : j < N
    · right
      exact ⟨j, hj, by simp only [swp, hf, dif_pos hj], firstIdx_some tb m v j hf⟩
    · left; simp only [swp, hf, dif_neg hj]

/-- Two tables that agree below n send different commitments to different points. -/
theorem swp_agree (wc wc' : ℕ → W) (N n n' : ℕ) (hw : ∀ j < n, wc' j = wc j) (w w' : W)
    (h : swp wc N n (.inl w) = swp wc' N n' (.inl w')) : w = w' := by
  rcases swp_cases wc N n w with h1 | ⟨j, hj, h1, hjn, hv⟩ <;>
    rcases swp_cases wc' N n' w' with h2 | ⟨j', hj', h2, _, hv'⟩
  · rw [h1, h2] at h; exact Sum.inl.inj h
  · rw [h1, h2] at h; cases h
  · rw [h1, h2] at h; cases h
  · rw [h1, h2] at h
    have e : j = j' := Fin.mk.inj (Sum.inr.inj h)
    subst e
    rw [← hv, ← hv', hw j hjn]

/-- The table m with c at x. -/
noncomputable def updO {Q C : Type} (m : Q → Option C) (x : Q) (c : C) : Q → Option C :=
  Function.update m x (some c)

/-- The forgery's hash point, from the table at the end of the run. -/
noncomputable def ptH (N : ℕ) (fk : (Out × ℕ × List Msg) × (ℕ → W) → Kq)
    (fw : (Out × ℕ × List Msg) × (ℕ → W) → W) (o : (Out × ℕ × List Msg) × (ℕ → W)) :
    Kq × (W ⊕ Fin N) :=
  (fk o, swp o.2 N o.1.2.1 (.inl (fw o)))

noncomputable def bH (key : Msg → Kq) (Wh : Coin → C → W) (sgh : Coin → C → Sg) (N : ℕ)
    (w0 : W) (cs : ℕ → Coin) (fk : (Out × ℕ × List Msg) × (ℕ → W) → Kq)
    (fw : (Out × ℕ × List Msg) × (ℕ → W) → W) :
    SA Kq W C Sg Msg Out → ℕ → (ℕ → W) → List Msg → (Kq × (W ⊕ Fin N) → Option C)
      → HA ((Kq × (W ⊕ Fin N)) × W) C (((Out × ℕ × List Msg) × (ℕ → W)) × C)
  | .done o, n, wc, M, mm =>
    match mm (ptH N fk fw ((o, n, M), wc)) with
    | some c => .done (((o, n, M), wc), c)
    | none => .ask (ptH N fk fw ((o, n, M), wc), fw ((o, n, M), wc)) fun c =>
        .done (((o, n, M), wc), c)
  | .hash κ w k, n, wc, M, mm =>
    match mm (κ, swp wc N n (.inl w)) with
    | some c => bH key Wh sgh N w0 cs fk fw (k c) n wc M mm
    | none => .ask ((κ, swp wc N n (.inl w)), w) fun c =>
        bH key Wh sgh N w0 cs fk fw (k c) n wc M
          (updO mm (κ, swp wc N n (.inl w)) c)
  | .sign μ k, n, wc, M, mm =>
    match mm (key μ, dpt N w0 n) with
    | some c => bH key Wh sgh N w0 cs fk fw (k (some (sgh (cs n) c))) (n + 1)
        (Function.update wc n (Wh (cs n) c)) (μ :: M) mm
    | none => .ask ((key μ, dpt N w0 n), w0) fun c =>
        bH key Wh sgh N w0 cs fk fw (k (some (sgh (cs n) c))) (n + 1)
          (Function.update wc n (Wh (cs n) c)) (μ :: M)
          (updO mm (key μ, dpt N w0 n) c)

section bh
variable (key : Msg → Kq) (Wh : Coin → C → W) (sgh : Coin → C → Sg) (N : ℕ) (w0 : W)
  (cs : ℕ → Coin) (fk : (Out × ℕ × List Msg) × (ℕ → W) → Kq)
  (fw : (Out × ℕ × List Msg) × (ℕ → W) → W)

theorem bH_erase (a : SA Kq W C Sg Msg Out) (n : ℕ) (wc : ℕ → W) (M : List Msg)
    (mm : Kq × (W ⊕ Fin N) → Option C) :
    (bH key Wh sgh N w0 cs fk fw a n wc M mm).mapQ Prod.fst
      = ((toHAh key Wh sgh N w0 cs a n wc M).final (ptH N fk fw)).memo mm := by
  induction a generalizing n wc M mm with
  | done o =>
    cases h : mm (ptH N fk fw ((o, n, M), wc)) with
    | none => simp only [bH, toHAh, HA.final, HA.memo, h, HA.mapQ]
    | some c => simp only [bH, toHAh, HA.final, HA.memo, h, HA.mapQ]
  | hash κ w k ih =>
    cases h : mm (κ, swp wc N n (.inl w)) with
    | none =>
      simp only [bH, toHAh, HA.final, HA.memo, h, HA.mapQ, updO]
      congr 1
      funext c
      exact ih c n wc M _
    | some c =>
      simp only [bH, toHAh, HA.final, HA.memo, h]
      exact ih c n wc M mm
  | sign μ k ih =>
    cases h : mm (key μ, dpt N w0 n) with
    | none =>
      simp only [bH, toHAh, HA.final, HA.memo, h, HA.mapQ, updO]
      congr 1
      funext c
      exact ih _ _ _ _ _
    | some c =>
      simp only [bH, toHAh, HA.final, HA.memo, h]
      exact ih _ _ _ _ mm

/-- The end of a run keeps the count, the table below it and the messages it started with. -/
theorem bH_fin (a : SA Kq W C Sg Msg Out) (n : ℕ) (wc : ℕ → W) (M : List Msg)
    (mm : Kq × (W ⊕ Fin N) → Option C) (h : ℕ → C) :
    (∀ j < n, ((bH key Wh sgh N w0 cs fk fw a n wc M mm).out h).1.2 j = wc j) ∧
      ∀ m ∈ M, m ∈ ((bH key Wh sgh N w0 cs fk fw a n wc M mm).out h).1.1.2.2 := by
  induction a generalizing n wc M mm h with
  | done o =>
    cases hm : mm (ptH N fk fw ((o, n, M), wc)) with
    | none => simp [bH, hm, HA.out]
    | some c => simp [bH, hm, HA.out]
  | hash κ w k ih =>
    cases hm : mm (κ, swp wc N n (.inl w)) with
    | none => simp only [bH, hm, HA.out]; exact ih _ n wc M _ _
    | some c => simp only [bH, hm]; exact ih _ n wc M _ _
  | sign μ k ih =>
    have step : ∀ (c : C) (mm' : Kq × (W ⊕ Fin N) → Option C) (h' : ℕ → C),
        (∀ j < n, ((bH key Wh sgh N w0 cs fk fw (k (some (sgh (cs n) c))) (n + 1)
            (Function.update wc n (Wh (cs n) c)) (μ :: M) mm').out h').1.2 j = wc j) ∧
          ∀ m ∈ M, m ∈ ((bH key Wh sgh N w0 cs fk fw (k (some (sgh (cs n) c))) (n + 1)
            (Function.update wc n (Wh (cs n) c)) (μ :: M) mm').out h').1.1.2.2 := by
      intro c mm' h'
      obtain ⟨h1, h2⟩ := ih (some (sgh (cs n) c)) (n + 1) (Function.update wc n (Wh (cs n) c))
        (μ :: M) mm' h'
      refine ⟨fun j hj => ?_, fun m hm => h2 m (List.mem_cons_of_mem _ hm)⟩
      rw [h1 j (by omega), Function.update_of_ne (by omega)]
    cases hm : mm (key μ, dpt N w0 n) with
    | none => simp only [bH, hm, HA.out]; exact step _ _ _
    | some c => simp only [bH, hm]; exact step _ _ _

/-- In a run whose forgery is on a key no signature was made for, the query at the forgery's
point carries the forgery's commitment. -/
theorem bH_ann (a : SA Kq W C Sg Msg Out) (n : ℕ) (wc : ℕ → W) (M : List Msg)
    (mm : Kq × (W ⊕ Fin N) → Option C) (h : ℕ → C) (i : ℕ) (v : W)
    (hq : (bH key Wh sgh N w0 cs fk fw a n wc M mm).query h i
      = some (ptH N fk fw ((bH key Wh sgh N w0 cs fk fw a n wc M mm).out h).1, v))
    (hfr : ∀ m ∈ ((bH key Wh sgh N w0 cs fk fw a n wc M mm).out h).1.1.2.2,
      key m ≠ fk ((bH key Wh sgh N w0 cs fk fw a n wc M mm).out h).1) :
    v = fw ((bH key Wh sgh N w0 cs fk fw a n wc M mm).out h).1 := by
  induction a generalizing n wc M mm h i with
  | done o =>
    cases hm : mm (ptH N fk fw ((o, n, M), wc)) with
    | none =>
      simp only [bH, hm] at hq ⊢
      cases i with
      | zero =>
        simp only [HA.query, HA.out] at hq ⊢
        exact (Prod.mk.inj (Option.some.inj hq)).2.symm
      | succ i => simp [HA.query] at hq
    | some c =>
      simp only [bH, hm] at hq
      simp [HA.query] at hq
  | hash κ w k ih =>
    cases hm : mm (κ, swp wc N n (.inl w)) with
    | none =>
      simp only [bH, hm] at hq hfr ⊢
      cases i with
      | zero =>
        simp only [HA.query, HA.out] at hq ⊢
        obtain ⟨hp, hv⟩ := Prod.mk.inj (Option.some.inj hq)
        rw [← hv]
        have hs := (Prod.mk.inj hp).2
        exact swp_agree wc _ N n _ (bH_fin key Wh sgh N w0 cs fk fw _ n wc M _ _).1 w _ hs
      | succ i =>
        simp only [HA.query, HA.out] at hq hfr ⊢
        exact ih _ n wc M _ _ i hq hfr
    | some c =>
      simp only [bH, hm] at hq hfr ⊢
      exact ih _ n wc M mm h i hq hfr
  | sign μ k ih =>
    cases hm : mm (key μ, dpt N w0 n) with
    | none =>
      simp only [bH, hm] at hq hfr ⊢
      cases i with
      | zero =>
        simp only [HA.query, HA.out] at hq hfr ⊢
        obtain ⟨hp, hv⟩ := Prod.mk.inj (Option.some.inj hq)
        rw [← hv]
        obtain ⟨hk, hs⟩ := Prod.mk.inj hp
        by_cases hn : n < N
        · exact absurd hk (hfr μ ((bH_fin key Wh sgh N w0 cs fk fw _ (n + 1) _ (μ :: M) _ _).2 μ
            (List.mem_cons_self ..)))
        · have hd : dpt N w0 n = Sum.inl w0 := by rw [dpt, dif_neg hn]
          rw [hd] at hs ⊢
          rcases swp_cases (W := W) _ N _ _ with h2 | ⟨j, hj, h2, _, _⟩
          · rw [h2] at hs; exact Sum.inl.inj hs
          · rw [h2] at hs; cases hs
      | succ i =>
        simp only [HA.query, HA.out] at hq hfr ⊢
        exact ih _ _ _ _ _ _ i hq hfr
    | some c =>
      simp only [bH, hm] at hq hfr ⊢
      exact ih _ _ _ _ mm h i hq hfr

theorem bH_uniq (a : SA Kq W C Sg Msg Out) (h : ℕ → C) (i j : ℕ) (y : (Kq × (W ⊕ Fin N)) × W)
    (hi : (bH key Wh sgh N w0 cs fk fw a 0 (fun _ => w0) [] fun _ => none).query h i = some y)
    (hj : (bH key Wh sgh N w0 cs fk fw a 0 (fun _ => w0) [] fun _ => none).query h j = some y) :
    i = j := by
  have e := bH_erase key Wh sgh N w0 cs fk fw a 0 (fun _ => w0) [] fun _ => none
  have hi' := congrArg (Option.map Prod.fst) hi
  have hj' := congrArg (Option.map Prod.fst) hj
  rw [← HA.mapQ_query, e] at hi' hj'
  exact HA.query_inj _ (HA.memo_noRep _ _) h i j _ hi' hj'

end bh

section acc
variable {R L M Ω : Type} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M]
  [Module R M] [Inhabited C] [Fintype Ω] [Fintype C] [Fintype Kq] [Fintype W]
  (key : Ω → Msg → Kq) (Wh : Ω → Coin → C → W) (sgh : Ω → Coin → C → Sg) (N : ℕ) (w0 : W)
  (cs : Ω → ℕ → Coin) (fk : Ω → (Out × ℕ × List Msg) × (ℕ → W) → Kq)
  (fw : Ω → (Out × ℕ × List Msg) × (ℕ → W) → W) (adv : Ω → SA Kq W C Sg Msg Out)

/-- `runH` for ω from the start. -/
noncomputable def runΩ (p : (Kq × (W ⊕ Fin N) → C) × Ω) : (Out × ℕ × List Msg) × (ℕ → W) :=
  runH (key p.2) (Wh p.2) (sgh p.2) N w0 (cs p.2) p.1 (adv p.2) 0 (fun _ => w0) []

/-- `bH` for ω from the start. -/
noncomputable def bHΩ :
    Ω → HA ((Kq × (W ⊕ Fin N)) × W) C (((Out × ℕ × List Msg) × (ℕ → W)) × C) :=
  fun ω => bH (key ω) (Wh ω) (sgh ω) N w0 (cs ω) (fk ω) (fw ω) (adv ω) 0 (fun _ => w0) []
    fun _ => none

theorem runH_acc (q : ℕ) (hq : ∀ ω, (adv ω).asks q) (hfit : ∀ ω, (adv ω).fits N)
    (t : Ω → M) (ch : C → R) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (fz : Ω → (Out × ℕ × List Msg) × (ℕ → W) → L × M)
    (cR : Ω → (Out × ℕ × List Msg) × (ℕ → W) → R)
    (hsol : ∀ ω o, A (fz ω o).1 + (fz ω o).2 - cR ω o • t ω = up (fw ω o)) :
    (univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × Ω =>
        (∀ m ∈ (runΩ key Wh sgh N w0 cs adv p).1.2.2,
          key p.2 m ≠ fk p.2 (runΩ key Wh sgh N w0 cs adv p)) ∧
        cR p.2 (runΩ key Wh sgh N w0 cs adv p)
          = ch (p.1 (ptH N (fk p.2) (fw p.2) (runΩ key Wh sgh N w0 cs adv p))) ∧
        Nm (fz p.2 (runΩ key Wh sgh N w0 cs adv p)) ≤ B).card
        * Fintype.card C ^ (q + N + 1)
      ≤ (univ.filter fun x : Ω × (Fin (q + N + 1) → C) => ∃ i : Fin (q + N + 1),
          winsG (fun ω oc => (ptH N (fk ω) (fw ω) oc.1, fw ω oc.1))
            (fun ω oc => (fw ω oc.1, fz ω oc.1))
            (bHΩ key Wh sgh N w0 cs fk fw adv) t ch A up Nm B i x).card
        * Fintype.card C ^ Fintype.card (Kq × (W ⊕ Fin N)) := by
  rw [card_filter_snd, card_filter_fst, sum_mul, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  have h := asked_count (toHAh (key ω) (Wh ω) (sgh ω) N w0 (cs ω) (adv ω) 0 (fun _ => w0) [])
    (ptH N (fk ω) (fw ω)) (q + N)
    (toHAh_fitsQ (key ω) (Wh ω) (sgh ω) N w0 (cs ω) (adv ω) q N 0 _ [] (hq ω) (hfit ω))
    (fun oc => (∀ m ∈ oc.1.1.2.2, key ω m ≠ fk ω oc.1) ∧ cR ω oc.1 = ch oc.2
      ∧ Nm (fz ω oc.1) ≤ B)
  simp only [toHAh_run] at h
  rw [← bH_erase (key ω) (Wh ω) (sgh ω) N w0 (cs ω) (fk ω) (fw ω) (adv ω) 0 (fun _ => w0) []
    fun _ => none] at h
  simp only [HA.mapQ_out, HA.mapQ_query] at h
  refine le_trans (le_of_eq ?_) (le_trans h (Nat.mul_le_mul_right _ (card_le_card ?_)))
  · simp only [runΩ]
    congr!
  · intro hh hmem
    rw [Finset.filter_congr_decidable, mem_filter] at hmem
    obtain ⟨_, ⟨hfr, hc, hnm⟩, i, hqi, hans⟩ := hmem
    rw [mem_filter]
    refine ⟨mem_univ _, i, ?_, ?_, ?_⟩
    · simp only [bHΩ]
      cases hx : (bH (key ω) (Wh ω) (sgh ω) N w0 (cs ω) (fk ω) (fw ω) (adv ω) 0 (fun _ => w0) []
          fun _ => none).query (strm hh) (i : ℕ) with
      | none => rw [hx] at hqi; simp at hqi
      | some y =>
        rw [hx] at hqi
        have hy : y.1 = _ := Option.some.inj hqi
        have hv := bH_ann (key ω) (Wh ω) (sgh ω) N w0 (cs ω) (fk ω) (fw ω) (adv ω) 0
          (fun _ => w0) [] (fun _ => none) (strm hh) i y.2 (by rw [hx, ← hy]) hfr
        rw [← hv, ← hy]
    · simp only [bHΩ]
      rw [← hans, ← hc]
      exact hsol ω _
    · exact hnm

/-- `runH_acc` with a freshness condition that gives the one it needs on runs. -/
theorem runH_accF (q : ℕ) (hq : ∀ ω, (adv ω).asks q) (hfit : ∀ ω, (adv ω).fits N)
    (t : Ω → M) (ch : C → R) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (fz : Ω → (Out × ℕ × List Msg) × (ℕ → W) → L × M)
    (cR : Ω → (Out × ℕ × List Msg) × (ℕ → W) → R)
    (hsol : ∀ ω o, A (fz ω o).1 + (fz ω o).2 - cR ω o • t ω = up (fw ω o))
    (Fr : Ω → (Out × ℕ × List Msg) × (ℕ → W) → Prop)
    (hFr : ∀ p : (Kq × (W ⊕ Fin N) → C) × Ω, Fr p.2 (runΩ key Wh sgh N w0 cs adv p) →
      ∀ m ∈ (runΩ key Wh sgh N w0 cs adv p).1.2.2,
        key p.2 m ≠ fk p.2 (runΩ key Wh sgh N w0 cs adv p)) :
    (univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × Ω =>
        Fr p.2 (runΩ key Wh sgh N w0 cs adv p) ∧
        cR p.2 (runΩ key Wh sgh N w0 cs adv p)
          = ch (p.1 (ptH N (fk p.2) (fw p.2) (runΩ key Wh sgh N w0 cs adv p))) ∧
        Nm (fz p.2 (runΩ key Wh sgh N w0 cs adv p)) ≤ B).card
        * Fintype.card C ^ (q + N + 1)
      ≤ (univ.filter fun x : Ω × (Fin (q + N + 1) → C) => ∃ i : Fin (q + N + 1),
          winsG (fun ω oc => (ptH N (fk ω) (fw ω) oc.1, fw ω oc.1))
            (fun ω oc => (fw ω oc.1, fz ω oc.1))
            (bHΩ key Wh sgh N w0 cs fk fw adv) t ch A up Nm B i x).card
        * Fintype.card C ^ Fintype.card (Kq × (W ⊕ Fin N)) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun p hp => ?_))
    (runH_acc key Wh sgh N w0 cs fk fw adv q hq hfit t ch A up Nm B fz cR hsol)
  rw [Finset.filter_congr_decidable, mem_filter] at hp
  exact mem_filter.mpr ⟨mem_univ _, hFr p hp.2.1, hp.2.2⟩

/-- The forking bound for the hint-form game: acc ≤ Q/|C| + √(Q·ext) with Q = q + N + 1. -/
theorem runH_fork [Nonempty Ω] (q : ℕ) (t : Ω → M) (ch : C → R)
    (hch : Function.Injective ch) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (fz : Ω → (Out × ℕ × List Msg) × (ℕ → W) → L × M) :
    ((univ.filter fun x : Ω × (Fin (q + N + 1) → C) => ∃ i : Fin (q + N + 1),
        winsG (fun ω oc => (ptH N (fk ω) (fw ω) oc.1, fw ω oc.1))
          (fun ω oc => (fw ω oc.1, fz ω oc.1))
          (bHΩ key Wh sgh N w0 cs fk fw adv) t ch A up Nm B i x).card : ℝ)
        / Fintype.card (Ω × (Fin (q + N + 1) → C))
      ≤ ((q + N + 1 : ℕ) : ℝ) / Fintype.card C
        + Real.sqrt (((q + N + 1 : ℕ) : ℝ)
          * (((univ.filter fun y : (Ω × (Fin (q + N + 1) → C)) × C => ∃ i : Fin (q + N + 1),
              winsG (fun ω oc => (ptH N (fk ω) (fw ω) oc.1, fw ω oc.1))
                (fun ω oc => (fw ω oc.1, fz ω oc.1))
                (bHΩ key Wh sgh N w0 cs fk fw adv) t ch A up Nm B i y.1 ∧
              forkSolG (fun ω oc => (fw ω oc.1, fz ω oc.1))
                (bHΩ key Wh sgh N w0 cs fk fw adv) t ch A Nm B i y.1
                (y.1.1, Function.update y.1.2 i y.2)).card : ℝ)
            / (Fintype.card (Ω × (Fin (q + N + 1) → C)) * Fintype.card C))) :=
by
  have h := fork_countG_prob (q := q + N + 1)
    (fun (ω : Ω) (oc : ((Out × ℕ × List Msg) × (ℕ → W)) × C) =>
      (ptH N (fk ω) (fw ω) oc.1, fw ω oc.1))
    (fun (ω : Ω) (oc : ((Out × ℕ × List Msg) × (ℕ → W)) × C) => (fw ω oc.1, fz ω oc.1))
    (fun _ _ _ h => (Prod.mk.inj h).2) (bHΩ key Wh sgh N w0 cs fk fw adv) t ch hch A up Nm B
    (fun ω h i j y => bH_uniq (key ω) (Wh ω) (sgh ω) N w0 (cs ω) (fk ω) (fw ω) (adv ω) h i j y)
  convert h

end acc

#print axioms bH_erase
#print axioms bH_ann
#print axioms bH_uniq
#print axioms runH_acc
#print axioms runH_accF
#print axioms runH_fork
