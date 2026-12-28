/-
An oracle that is a function against a list of answers, for `Fork.HA`.

An algorithm that asks no query twice and at most n queries sees the same thing from a
uniform function Q → C as from n uniform answers handed out in order. `lazy_count`: for any
property P of the transcript (the queries with their answers, and the output),
  #{H | P(transcript under H)} · |C|^n = #{h | P(transcript under h)} · |C|^|Q|,
so the two probabilities are equal. `trL_out` and `trL_query` read `HA.out` and `HA.query`
off the transcript, which is what `Fork.winsAt` is stated in.
-/
import Fork

open Finset Classical

variable {Q C Out : Type}

/-- The transcript under a function oracle. -/
def HA.trF : HA Q C Out → (Q → C) → List (Q × C) × Out
  | .done o, _ => ([], o)
  | .ask x k, H => ((x, H x) :: ((k (H x)).trF H).1, ((k (H x)).trF H).2)

/-- The transcript when the n-th query is answered h n. -/
def HA.trL : HA Q C Out → (ℕ → C) → List (Q × C) × Out
  | .done o, _ => ([], o)
  | .ask x k, h =>
    ((x, h 0) :: ((k (h 0)).trL fun n => h (n + 1)).1, ((k (h 0)).trL fun n => h (n + 1)).2)

/-- x is never asked. -/
def HA.avoids (x : Q) : HA Q C Out → Prop
  | .done _ => True
  | .ask y k => y ≠ x ∧ ∀ c, (k c).avoids x

/-- No query is asked twice on any path. -/
def HA.noRep : HA Q C Out → Prop
  | .done _ => True
  | .ask x k => ∀ c, (k c).avoids x ∧ (k c).noRep

/-- At most n queries on any path. -/
def HA.fitsQ : HA Q C Out → ℕ → Prop
  | .done _, _ => True
  | .ask _ _, 0 => False
  | .ask _ k, n + 1 => ∀ c, (k c).fitsQ n

theorem HA.trF_update (a : HA Q C Out) (x : Q) (ha : a.avoids x) (H : Q → C) (c : C) :
    a.trF (Function.update H x c) = a.trF H := by
  induction a with
  | done o => rfl
  | ask y k ih =>
    obtain ⟨hy, hk⟩ := ha
    simp only [HA.trF, Function.update_of_ne hy]
    rw [ih _ (hk _)]

theorem HA.trL_out (a : HA Q C Out) (h : ℕ → C) : (a.trL h).2 = a.out h := by
  induction a generalizing h with
  | done o => rfl
  | ask x k ih => simp only [HA.trL, HA.out, ih]

theorem HA.trL_query (a : HA Q C Out) (h : ℕ → C) (n : ℕ) :
    (a.trL h).1[n]? = (a.query h n).map fun x => (x, h n) := by
  induction a generalizing h n with
  | done o => simp [HA.trL, HA.query]
  | ask x k ih =>
    cases n with
    | zero => simp [HA.trL, HA.query]
    | succ n => simp [HA.trL, HA.query, ih]

theorem trL_ask_strm [Inhabited C] {n : ℕ} (x : Q) (k : C → HA Q C Out) (h : Fin (n + 1) → C) :
    (HA.ask x k).trL (strm h)
      = ((x, h 0) :: ((k (h 0)).trL (strm (Fin.tail h))).1,
          ((k (h 0)).trL (strm (Fin.tail h))).2) := by
  have e0 : strm h 0 = h 0 := by
    unfold strm
    rw [dif_pos (Nat.succ_pos n)]
    rfl
  have et : (fun m => strm h (m + 1)) = strm (Fin.tail h) := by
    funext m
    unfold strm
    by_cases hm : m < n
    · rw [dif_pos hm, dif_pos (Nat.succ_lt_succ hm)]
      rfl
    · rw [dif_neg hm, dif_neg (by omega)]
  simp only [HA.trL, e0, et]

/-- A uniform function and n uniform answers give the transcript the same distribution. -/
theorem lazy_count [Fintype Q] [Fintype C] [Inhabited C] (a : HA Q C Out) (n : ℕ)
    (P : List (Q × C) × Out → Prop) (hn : a.noRep) (hf : a.fitsQ n) :
    (univ.filter fun H : Q → C => P (a.trF H)).card * Fintype.card C ^ n
      = (univ.filter fun h : Fin n → C => P (a.trL (strm h))).card
        * Fintype.card C ^ Fintype.card Q := by
  induction a generalizing n P with
  | done o =>
    simp only [HA.trF, HA.trL]
    by_cases hP : P ([], o)
    · simp [hP, mul_comm]
    · simp [hP]
  | ask x k ih =>
    cases n with
    | zero => exact hf.elim
    | succ n =>
      have hFc : ∀ c, ((univ.filter fun H : Q → C => P ((HA.ask x k).trF H)).filter
            fun H => H x = c).card * Fintype.card C
          = (univ.filter fun H : Q → C =>
            P ((x, c) :: ((k c).trF H).1, ((k c).trF H).2)).card := by
        intro c
        rw [← card_univ (α := C), ← card_product]
        refine card_bij (fun p _ => Function.update p.1 x p.2) ?_ ?_ ?_
        · rintro ⟨H, c'⟩ hp
          obtain ⟨hH, -⟩ := mem_product.mp hp
          obtain ⟨hH1, hHx⟩ := mem_filter.mp hH
          have hP := (mem_filter.mp hH1).2
          simp only [HA.trF] at hP
          simp only at hHx
          rw [hHx] at hP
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [HA.trF_update _ x (hn c).1]
          exact hP
        · rintro ⟨H, c'⟩ hp ⟨H', c''⟩ hp' e
          have hx : H x = c := (mem_filter.mp (mem_product.mp hp).1).2
          have hx' : H' x = c := (mem_filter.mp (mem_product.mp hp').1).2
          simp only at e
          have ec : c' = c'' := by simpa using congrFun e x
          have eH : H = H' := by
            funext y
            by_cases hy : y = x
            · rw [hy, hx, hx']
            · simpa [Function.update_of_ne hy] using congrFun e y
          rw [eH, ec]
        · intro G hG
          have hP := (mem_filter.mp hG).2
          refine ⟨(Function.update G x c, G x), ?_, by simp⟩
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩,
            mem_univ _⟩
          simp only [HA.trF, Function.update_self]
          rw [HA.trF_update _ x (hn c).1]
          exact hP
      have hLc : ∀ c, ((univ.filter fun h : Fin (n + 1) → C =>
            P ((HA.ask x k).trL (strm h))).filter fun h => h 0 = c).card
          = (univ.filter fun h : Fin n → C =>
            P ((x, c) :: ((k c).trL (strm h)).1, ((k c).trL (strm h)).2)).card := by
        intro c
        refine card_bij (fun h _ => Fin.tail h) ?_ ?_ ?_
        · intro h hh
          obtain ⟨h1, h0⟩ := mem_filter.mp hh
          have hP := (mem_filter.mp h1).2
          rw [trL_ask_strm, h0] at hP
          exact mem_filter.mpr ⟨mem_univ _, hP⟩
        · intro h hh h' hh' e
          have h0 : h 0 = c := (mem_filter.mp hh).2
          have h0' : h' 0 = c := (mem_filter.mp hh').2
          rw [← Fin.cons_self_tail h, ← Fin.cons_self_tail h', e, h0, h0']
        · intro g hg
          refine ⟨(Fin.cons c g : Fin (n + 1) → C), ?_, Fin.tail_cons _ _⟩
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.cons_zero _ _⟩
          rw [trL_ask_strm]
          simp only [Fin.cons_zero, Fin.tail_cons]
          exact (mem_filter.mp hg).2
      calc (univ.filter fun H : Q → C => P ((HA.ask x k).trF H)).card * Fintype.card C ^ (n + 1)
          = (univ.filter fun H : Q → C => P ((HA.ask x k).trF H)).card * Fintype.card C
              * Fintype.card C ^ n := by ring
        _ = ∑ c, (univ.filter fun H : Q → C =>
              P ((x, c) :: ((k c).trF H).1, ((k c).trF H).2)).card * Fintype.card C ^ n := by
            rw [card_eq_sum_card_fiberwise (f := fun H : Q → C => H x) (t := univ)
              (fun _ _ => mem_univ _), sum_mul, sum_mul]
            exact sum_congr rfl fun c _ => by rw [hFc c]
        _ = ∑ c, (univ.filter fun h : Fin n → C =>
              P ((x, c) :: ((k c).trL (strm h)).1, ((k c).trL (strm h)).2)).card
                * Fintype.card C ^ Fintype.card Q :=
            sum_congr rfl fun c _ => ih c n (fun tr => P ((x, c) :: tr.1, tr.2)) (hn c).2 (hf c)
        _ = _ := by
            rw [card_eq_sum_card_fiberwise (f := fun h : Fin (n + 1) → C => h 0) (t := univ)
              (fun _ _ => mem_univ _), sum_mul]
            exact sum_congr rfl fun c _ => by rw [hLc c]

#print axioms lazy_count
#print axioms HA.trL_query
