/-
The signer's challenges sampled in advance.

In `runH` signature n takes its challenge from the oracle at a dummy point. `runS` is the same
game driven by a list of samples: signature n takes sample n, uses its challenge fc and what
Wx and sgx make of it, and programs the oracle at the dummy point with that challenge. It
returns the table of programmed points, and `ovr H pg` is the oracle the adversary saw.
`runS_count`: with the n-th challenge the n-th of N uniform values, a property of the oracle
seen and the run's end has the same probability as in `runH`,
  #{(H, d) | P (ovr H pg) (runS …)} = #{H | P H (runH …)} · |C|^N.
`runS_map`: the game depends on a sample only through fc, Wx and sgx of it.
-/
import Hop

open Finset Classical

set_option linter.unusedSectionVars false

/-- Runs of a fixed value at one coordinate, when the property does not look at it. -/
theorem fiber_indep {α C : Type} [Fintype α] [Fintype C] (f : α → C) (upd : α → C → α)
    (h1 : ∀ a c, f (upd a c) = c) (h2 : ∀ a c c', upd (upd a c) c' = upd a c')
    (h3 : ∀ a, upd a (f a) = a) (Φ : α → Prop) (hΦ : ∀ a c, Φ (upd a c) ↔ Φ a) (c : C) :
    (univ.filter fun a => f a = c ∧ Φ a).card * Fintype.card C = (univ.filter Φ).card := by
  rw [← card_univ (α := C), ← card_product]
  refine card_bij (fun p _ => upd p.1 p.2) ?_ ?_ ?_
  · rintro ⟨a, c'⟩ hp
    obtain ⟨_, _, ha⟩ := mem_filter.mp (mem_product.mp hp).1
    exact mem_filter.mpr ⟨mem_univ _, (hΦ a c').mpr ha⟩
  · rintro ⟨a, c'⟩ hp ⟨b, c''⟩ hp' e
    obtain ⟨_, fa, _⟩ := mem_filter.mp (mem_product.mp hp).1
    obtain ⟨_, fb, _⟩ := mem_filter.mp (mem_product.mp hp').1
    simp only at e fa fb
    have ec : c' = c'' := by rw [← h1 a c', e, h1]
    have ea : a = b := by
      rw [← h3 a, ← h3 b, fa, fb, ← h2 a c' c, ← h2 b c'' c, e]
    rw [ea, ec]
  · intro b hb
    refine ⟨(upd b c, f b), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1 b c, ?_⟩,
      mem_univ _⟩, ?_⟩
    · exact (hΦ b c).mpr (mem_filter.mp hb).2
    · simp only [h2, h3]

theorem card_fst_filter {α β : Type} [Fintype α] [Fintype β] (Φ : α → Prop) :
    (univ.filter fun p : α × β => Φ p.1).card = (univ.filter Φ).card * Fintype.card β := by
  have e : (univ.filter fun p : α × β => Φ p.1) = (univ.filter Φ) ×ˢ (univ : Finset β) := by
    ext ⟨a, b⟩; simp
  rw [e, card_product, card_univ]

variable {Kq W C Sg Msg Coin Out X : Type}

/-- H with the programmed points of pg. -/
def ovr {Q : Type} (H : Q → C) (pg : Q → Option C) : Q → C := fun x => (pg x).getD (H x)

/-- The table pg with c at x. -/
noncomputable def pgSet {Q : Type} (pg : Q → Option C) (x : Q) (c : C) : Q → Option C :=
  Function.update pg x (some c)

theorem pgSet_self {Q : Type} (pg : Q → Option C) (x : Q) (c : C) : pgSet pg x c x = some c := by
  unfold pgSet; exact Function.update_self _ _ _

theorem pgSet_ne {Q : Type} (pg : Q → Option C) (x y : Q) (c : C) (h : y ≠ x) :
    pgSet pg x c y = pg y := by
  unfold pgSet; exact Function.update_of_ne h _ _

theorem strm_lt [Inhabited C] {N : ℕ} (d : Fin N → C) (n : ℕ) (hn : n < N) :
    strm d n = d ⟨n, hn⟩ := by
  unfold strm; rw [dif_pos hn]

/-- The programmed game with the signer's samples given in advance. -/
noncomputable def runS (key : Msg → Kq) (fc : X → C) (Wx : X → W) (sgx : X → Sg) (N : ℕ)
    (w0 : W) (smp : ℕ → X) (H : Kq × (W ⊕ Fin N) → C) :
    SA Kq W C Sg Msg Out → ℕ → (ℕ → W) → List Msg → (Kq × (W ⊕ Fin N) → Option C)
      → ((Out × ℕ × List Msg) × (ℕ → W)) × (Kq × (W ⊕ Fin N) → Option C)
  | .done o, n, wc, M, pg => (((o, n, M), wc), pg)
  | .hash κ w k, n, wc, M, pg =>
    runS key fc Wx sgx N w0 smp H (k (ovr H pg (κ, swp wc N n (.inl w)))) n wc M pg
  | .sign μ k, n, wc, M, pg =>
    runS key fc Wx sgx N w0 smp H (k (some (sgx (smp n)))) (n + 1)
      (Function.update wc n (Wx (smp n))) (μ :: M) (pgSet pg (key μ, dpt N w0 n) (fc (smp n)))

/-- The game depends on a sample only through what is made of it. -/
theorem runS_map {Y : Type} (f : Y → X) (key : Msg → Kq) (fc : X → C) (Wx : X → W)
    (sgx : X → Sg) (N : ℕ) (w0 : W) (smp : ℕ → Y) (H : Kq × (W ⊕ Fin N) → C)
    (a : SA Kq W C Sg Msg Out) (n : ℕ) (wc : ℕ → W) (M : List Msg)
    (pg : Kq × (W ⊕ Fin N) → Option C) :
    runS key (fc ∘ f) (Wx ∘ f) (sgx ∘ f) N w0 smp H a n wc M pg
      = runS key fc Wx sgx N w0 (f ∘ smp) H a n wc M pg := by
  induction a generalizing n wc M pg with
  | done o => rfl
  | hash κ w k ih => simp only [runS]; exact ih _ n wc M pg
  | sign μ k ih => simp only [runS, Function.comp]; exact ih _ _ _ _ _

/-- Samples below n are not read from n on. -/
theorem runS_congr (key : Msg → Kq) (fc : X → C) (Wx : X → W) (sgx : X → Sg) (N : ℕ)
    (w0 : W) (smp smp' : ℕ → X) (H : Kq × (W ⊕ Fin N) → C) (a : SA Kq W C Sg Msg Out) (n : ℕ)
    (wc : ℕ → W) (M : List Msg) (pg : Kq × (W ⊕ Fin N) → Option C)
    (h : ∀ i, n ≤ i → smp i = smp' i) :
    runS key fc Wx sgx N w0 smp H a n wc M pg = runS key fc Wx sgx N w0 smp' H a n wc M pg := by
  induction a generalizing n wc M pg with
  | done o => rfl
  | hash κ w k ih => simp only [runS]; exact ih _ n wc M pg h
  | sign μ k ih =>
    simp only [runS]
    rw [h n (le_refl n)]
    exact ih _ (n + 1) _ _ _ fun i hi => h i (by omega)

/-- The oracle is only read through `ovr`. -/
theorem runS_ovr (key : Msg → Kq) (fc : X → C) (Wx : X → W) (sgx : X → Sg) (N : ℕ)
    (w0 : W) (smp : ℕ → X) (H H' : Kq × (W ⊕ Fin N) → C) (a : SA Kq W C Sg Msg Out) (n : ℕ)
    (wc : ℕ → W) (M : List Msg) (pg : Kq × (W ⊕ Fin N) → Option C)
    (h : ∀ x, pg x = none → H x = H' x) :
    runS key fc Wx sgx N w0 smp H a n wc M pg = runS key fc Wx sgx N w0 smp H' a n wc M pg := by
  induction a generalizing n wc M pg with
  | done o => rfl
  | hash κ w k ih =>
    simp only [runS]
    have e : ovr H pg (κ, swp wc N n (.inl w)) = ovr H' pg (κ, swp wc N n (.inl w)) := by
      unfold ovr
      cases hp : pg (κ, swp wc N n (.inl w)) with
      | none => simp only [Option.getD_none]; exact h _ hp
      | some c => rfl
    rw [e]
    exact ih _ n wc M pg h
  | sign μ k ih =>
    simp only [runS]
    refine ih _ _ _ _ _ fun x hx => h x ?_
    by_cases hxe : x = (key μ, dpt N w0 n)
    · rw [hxe, pgSet_self] at hx; cases hx
    · rwa [pgSet_ne _ _ _ _ hxe] at hx

/-- Only dummy points of signatures from n on are programmed. -/
theorem runS_pg (key : Msg → Kq) (fc : X → C) (Wx : X → W) (sgx : X → Sg) (N : ℕ)
    (w0 : W) (smp : ℕ → X) (H : Kq × (W ⊕ Fin N) → C) (a : SA Kq W C Sg Msg Out) (m n : ℕ)
    (wc : ℕ → W) (M : List Msg) (pg : Kq × (W ⊕ Fin N) → Option C) (hN : n + m ≤ N)
    (hfit : a.fits m) (x : Kq × (W ⊕ Fin N)) (hx : ∀ j : Fin N, n ≤ j.val → x.2 ≠ .inr j) :
    (runS key fc Wx sgx N w0 smp H a n wc M pg).2 x = pg x := by
  induction a generalizing m n wc M pg with
  | done o => rfl
  | hash κ w k ih => simp only [runS]; exact ih _ m n wc M pg hN (hfit _) hx
  | sign μ k ih =>
    cases m with
    | zero => exact hfit.elim
    | succ m =>
      have hn : n < N := by omega
      simp only [runS]
      rw [ih _ m (n + 1) _ _ _ (by omega) (hfit _) fun j hj => hx j (by omega)]
      refine pgSet_ne _ _ _ _ fun e => hx ⟨n, hn⟩ (le_refl n) ?_
      rw [e, dpt, dif_pos hn]

theorem swp_inr_lt (tb : ℕ → W) (N m : ℕ) (v : W) (j : Fin N)
    (h : swp tb N m (.inl v) = .inr j) : j.val < m := by
  cases hf : firstIdx tb m v with
  | none => simp only [swp, hf] at h; cases h
  | some i =>
    by_cases hi : i < N
    · simp only [swp, hf, dif_pos hi] at h
      rw [← Sum.inr.inj h]
      exact (firstIdx_some tb m v i hf).1
    · simp only [swp, hf, dif_neg hi] at h; cases h

section count
variable [Fintype Kq] [Fintype W] [Fintype C] [Inhabited C]

/-- A property of the oracle seen and the run's end has the same probability with the signer's
challenges sampled in advance as with the oracle giving them. -/
theorem runS_count (key : Msg → Kq) (Wh : Coin → C → W) (sgh : Coin → C → Sg) (N : ℕ) (w0 : W)
    (cs : ℕ → Coin) (a : SA Kq W C Sg Msg Out) (m n : ℕ) (wc : ℕ → W) (M : List Msg)
    (pg : Kq × (W ⊕ Fin N) → Option C) (hN : n + m ≤ N) (hfit : a.fits m)
    (hpg : ∀ κ (j : Fin N), n ≤ j.val → pg (κ, .inr j) = none)
    (P : (Kq × (W ⊕ Fin N) → C) → (Out × ℕ × List Msg) × (ℕ → W) → Prop) :
    (univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C) =>
        P (ovr p.1 (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 a n wc M pg).2)
          (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 a n wc M pg).1).card
      = (univ.filter fun H : Kq × (W ⊕ Fin N) → C =>
          P (ovr H pg) (runH key Wh sgh N w0 cs (ovr H pg) a n wc M)).card
        * Fintype.card C ^ N := by
  induction a generalizing m n wc M pg P with
  | done o =>
    have h := card_fst_filter (β := Fin N → C)
      (fun H : Kq × (W ⊕ Fin N) → C => P (ovr H pg) ((o, n, M), wc))
    have hc : Fintype.card (Fin N → C) = Fintype.card C ^ N := by simp
    rw [hc] at h
    refine Eq.trans (congrArg card (Finset.ext fun p => ?_))
      (Eq.trans h (congrArg (· * _) (congrArg card (Finset.ext fun H => ?_))))
    · simp only [mem_filter, mem_univ, true_and]; rfl
    · simp only [mem_filter, mem_univ, true_and]; rfl
  | hash κ w k ih =>
    have hpt : ∀ j : Fin N, n ≤ j.val → (κ, swp wc N n (Sum.inl w)).2 ≠ Sum.inr j :=
      fun j hj e => absurd (swp_inr_lt wc N n w j e) (by omega)
    have hfin : ∀ (c : C) (p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C)),
        ovr p.1 (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (k c) n wc M pg).2 (κ, swp wc N n (.inl w))
          = ovr p.1 pg (κ, swp wc N n (.inl w)) := by
      intro c p
      unfold ovr
      rw [runS_pg _ _ _ _ N w0 _ p.1 (k c) m n wc M pg hN (hfit c) _ hpt]
    rw [card_eq_sum_card_fiberwise
        (f := fun p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C) => ovr p.1 pg (κ, swp wc N n (.inl w)))
        (t := univ) (fun _ _ => mem_univ _),
      card_eq_sum_card_fiberwise
        (f := fun H : Kq × (W ⊕ Fin N) → C => ovr H pg (κ, swp wc N n (.inl w)))
        (t := univ) (fun _ _ => mem_univ _), sum_mul]
    refine sum_congr rfl fun c _ => ?_
    have h := ih c m n wc M pg hN (hfit c) hpg
      (fun E r => E (κ, swp wc N n (.inl w)) = c ∧ P E r)
    refine Eq.trans (congrArg card (Finset.ext fun p => ?_))
      (Eq.trans h (congrArg (· * _) (congrArg card (Finset.ext fun H => ?_))))
    · simp only [mem_filter, mem_univ, true_and]
      simp only [runS]
      constructor
      · rintro ⟨hP, hc⟩
        rw [hc] at hP
        exact ⟨(hfin c p).trans hc, hP⟩
      · rintro ⟨hc', hP⟩
        have hc := (hfin c p).symm.trans hc'
        rw [hc]
        exact ⟨hP, rfl⟩
    · simp only [mem_filter, mem_univ, true_and]
      simp only [runH]
      constructor
      · rintro ⟨hc, hP⟩
        rw [hc]
        exact ⟨hP, rfl⟩
      · rintro ⟨hP, hc⟩
        rw [hc] at hP
        exact ⟨hc, hP⟩
  | sign μ k ih =>
    cases m with
    | zero => exact hfit.elim
    | succ m =>
      have hn : n < N := by omega
      have hd : dpt N w0 n = Sum.inr (⟨n, hn⟩ : Fin N) := by rw [dpt, dif_pos hn]
      have hfresh : pg (key μ, dpt N w0 n) = none := by rw [hd]; exact hpg _ ⟨n, hn⟩ (le_refl n)
      have hC : 0 < Fintype.card C := Fintype.card_pos
      have hih : ∀ c : C,
          (univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C) =>
            P (ovr p.1 (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M) (pgSet pg (key μ, dpt N w0 n) c)).2)
        (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M) (pgSet pg (key μ, dpt N w0 n) c)).1).card
          = (univ.filter fun H : Kq × (W ⊕ Fin N) → C =>
            P (ovr H (pgSet pg (key μ, dpt N w0 n) c)) (runH key Wh sgh N w0 cs (ovr H (pgSet pg (key μ, dpt N w0 n) c))
        (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M))).card * Fintype.card C ^ N := by
        intro c
        refine ih _ m (n + 1) _ _ _ (by omega) (hfit _) (fun κ j hj => ?_) P
        rw [pgSet_ne _ _ _ _ (fun e => by
          rw [hd] at e
          have := congrArg Fin.val (Sum.inr.inj (Prod.mk.inj e).2)
          simp only at this
          omega)]
        exact hpg κ j (by omega)
      have hL : ∀ c : C,
          (univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C) =>
            p.2 ⟨n, hn⟩ = c ∧ P (ovr p.1 (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M) (pgSet pg (key μ, dpt N w0 n) c)).2)
        (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M) (pgSet pg (key μ, dpt N w0 n) c)).1).card * Fintype.card C
          = (univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C) =>
            P (ovr p.1 (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M) (pgSet pg (key μ, dpt N w0 n) c)).2)
        (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M) (pgSet pg (key μ, dpt N w0 n) c)).1).card := by
        intro c
        refine fiber_indep (fun p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C) => p.2 ⟨n, hn⟩)
          (fun p c' => (p.1, Function.update p.2 ⟨n, hn⟩ c'))
          (fun p c' => Function.update_self _ _ _) (fun p c' c'' => by simp)
          (fun p => by simp) _ (fun p c' => ?_) c
        have e := runS_congr key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2)
          (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm (Function.update p.2 ⟨n, hn⟩ c') i))
          (fun i => (cs i, strm p.2 i)) p.1 (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M) (pgSet pg (key μ, dpt N w0 n) c)
          (fun i hi => by
            unfold strm
            by_cases hiN : i < N
            · rw [dif_pos hiN, dif_pos hiN,
                Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
            · rw [dif_neg hiN, dif_neg hiN])
        simp only [e]
      have hov : ∀ H : Kq × (W ⊕ Fin N) → C,
          ovr H (pgSet pg (key μ, dpt N w0 n) (H (key μ, dpt N w0 n))) = ovr H pg := by
        intro H
        funext x
        unfold ovr
        by_cases hx : x = (key μ, dpt N w0 n)
        · rw [hx, pgSet_self, hfresh]; rfl
        · rw [pgSet_ne _ _ _ _ hx]
      have hR : ∀ c : C,
          (univ.filter fun H : Kq × (W ⊕ Fin N) → C =>
            H (key μ, dpt N w0 n) = c ∧ P (ovr H (pgSet pg (key μ, dpt N w0 n) c)) (runH key Wh sgh N w0 cs (ovr H (pgSet pg (key μ, dpt N w0 n) c))
        (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M))).card * Fintype.card C
          = (univ.filter fun H : Kq × (W ⊕ Fin N) → C =>
            P (ovr H (pgSet pg (key μ, dpt N w0 n) c)) (runH key Wh sgh N w0 cs (ovr H (pgSet pg (key μ, dpt N w0 n) c))
        (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M))).card := by
        intro c
        refine fiber_indep (fun H : Kq × (W ⊕ Fin N) → C => H (key μ, dpt N w0 n))
          (fun H c' => Function.update H (key μ, dpt N w0 n) c')
          (fun H c' => Function.update_self _ _ _) (fun H c' c'' => by simp)
          (fun H => by simp) _ (fun H c' => ?_) c
        have e : ovr (Function.update H (key μ, dpt N w0 n) c') (pgSet pg (key μ, dpt N w0 n) c) = ovr H (pgSet pg (key μ, dpt N w0 n) c) := by
          funext x
          unfold ovr
          by_cases hx : x = (key μ, dpt N w0 n)
          · rw [hx, pgSet_self]; rfl
          · rw [pgSet_ne _ _ _ _ hx, Function.update_of_ne hx]
        simp only [e]
      have eL : (univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C) =>
            P (ovr p.1 (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (SA.sign μ k) n wc M pg).2)
              (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (SA.sign μ k) n wc M pg).1).card
          = ∑ c, (univ.filter fun p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C) =>
            p.2 ⟨n, hn⟩ = c ∧ P (ovr p.1 (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M) (pgSet pg (key μ, dpt N w0 n) c)).2)
        (runS key (fun x : Coin × C => x.2) (fun x => Wh x.1 x.2) (fun x => sgh x.1 x.2) N w0
          (fun i => (cs i, strm p.2 i)) p.1 (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M) (pgSet pg (key μ, dpt N w0 n) c)).1).card := by
        rw [card_eq_sum_card_fiberwise
          (f := fun p : (Kq × (W ⊕ Fin N) → C) × (Fin N → C) => p.2 ⟨n, hn⟩) (t := univ)
          (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun c _ => congrArg card (Finset.ext fun p => ?_)
        simp only [mem_filter, mem_univ, true_and]
        simp only [runS, strm_lt p.2 n hn]
        constructor
        · rintro ⟨hP, hc⟩; subst hc; exact ⟨rfl, hP⟩
        · rintro ⟨hc, hP⟩; subst hc; exact ⟨hP, rfl⟩
      have eR : (univ.filter fun H : Kq × (W ⊕ Fin N) → C =>
            P (ovr H pg) (runH key Wh sgh N w0 cs (ovr H pg) (SA.sign μ k) n wc M)).card
          = ∑ c, (univ.filter fun H : Kq × (W ⊕ Fin N) → C =>
            H (key μ, dpt N w0 n) = c ∧ P (ovr H (pgSet pg (key μ, dpt N w0 n) c)) (runH key Wh sgh N w0 cs (ovr H (pgSet pg (key μ, dpt N w0 n) c))
        (k (some (sgh (cs n) c))) (n + 1) (Function.update wc n (Wh (cs n) c)) (μ :: M))).card := by
        rw [card_eq_sum_card_fiberwise
          (f := fun H : Kq × (W ⊕ Fin N) → C => H (key μ, dpt N w0 n)) (t := univ)
          (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun c _ => congrArg card (Finset.ext fun H => ?_)
        have hE : ovr H pg (key μ, dpt N w0 n) = H (key μ, dpt N w0 n) := by
          unfold ovr; rw [hfresh]; rfl
        simp only [mem_filter, mem_univ, true_and]
        simp only [runH, hE]
        constructor
        · rintro ⟨hP, hc⟩; subst hc; rw [hov]; exact ⟨rfl, hP⟩
        · rintro ⟨hc, hP⟩; subst hc; rw [hov] at hP; exact ⟨hP, rfl⟩
      refine Nat.eq_of_mul_eq_mul_right hC ?_
      rw [eL, eR, sum_mul, sum_mul, sum_mul]
      refine sum_congr rfl fun c _ => ?_
      rw [hL c, hih c, ← hR c]
      ring

end count

#print axioms fiber_indep
#print axioms runS_pg
#print axioms runS_count
