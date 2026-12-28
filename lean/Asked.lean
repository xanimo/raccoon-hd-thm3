/-
An algorithm that asks the point its output depends on.

`HA.final pt` runs the algorithm and then asks the oracle at `pt` of the output, and returns
the output with that answer. After `HA.memo` it asks no point twice. `asked_count`: the runs
over a uniform oracle in which a property V of the output and the oracle's value at its point
holds are, as a fraction, at most the runs over n + 1 uniform answers in which V holds of the
output and the answer at some place i where the point was asked. That is the form of a win
`fork_count` takes.
-/
import Comp
import Forked

open Finset Classical

variable {Q C Out : Type}

/-- Asks the oracle at the output's point before stopping. -/
def HA.final (pt : Out → Q) : HA Q C Out → HA Q C (Out × C)
  | .done o => .ask (pt o) fun c => .done (o, c)
  | .ask x k => .ask x fun c => (k c).final pt

theorem HA.final_out (pt : Out → Q) (a : HA Q C Out) (H : Q → C) :
    ((a.final pt).trF H).2 = ((a.trF H).2, H (pt (a.trF H).2)) := by
  induction a with
  | done o => rfl
  | ask x k ih => simp only [HA.final, HA.trF, ih]

theorem HA.final_mem (pt : Out → Q) (a : HA Q C Out) (H : Q → C) :
    (pt (a.trF H).2, H (pt (a.trF H).2)) ∈ ((a.final pt).trF H).1 := by
  induction a with
  | done o => simp [HA.final, HA.trF]
  | ask x k ih =>
    simp only [HA.final, HA.trF]
    exact List.mem_cons_of_mem _ (ih _)

theorem HA.final_fitsQ (pt : Out → Q) (a : HA Q C Out) (n : ℕ) (hf : a.fitsQ n) :
    (a.final pt).fitsQ (n + 1) := by
  induction a generalizing n with
  | done o => exact fun _ => trivial
  | ask x k ih =>
    cases n with
    | zero => exact hf.elim
    | succ n => exact fun c => ih c n (hf c)

/-- Every query and answer of the algorithm is in the memoised transcript or in the table. -/
theorem HA.memo_mem (a : HA Q C Out) (m : Q → Option C) (H : Q → C)
    (hm : ∀ x c, m x = some c → H x = c) (e : Q × C) (he : e ∈ (a.trF H).1) :
    e ∈ ((a.memo m).trF H).1 ∨ m e.1 = some e.2 := by
  induction a generalizing m with
  | done o => simp [HA.trF] at he
  | ask x k ih =>
    simp only [HA.trF, List.mem_cons] at he
    cases h : m x with
    | none =>
      simp only [HA.memo, h, HA.trF, List.mem_cons]
      rcases he with he | he
      · exact Or.inl (Or.inl he)
      · have hm' : ∀ y c, Function.update m x (some (H x)) y = some c → H y = c := by
          intro y c hy
          by_cases hyx : y = x
          · rw [hyx, Function.update_self] at hy
            rw [hyx]
            exact Option.some.inj hy
          · rw [Function.update_of_ne hyx] at hy
            exact hm y c hy
        rcases ih _ _ hm' he with h1 | h1
        · exact Or.inl (Or.inr h1)
        · by_cases hex : e.1 = x
          · rw [hex, Function.update_self] at h1
            exact Or.inl (Or.inl (Prod.ext hex (Option.some.inj h1).symm))
          · rw [Function.update_of_ne hex] at h1
            exact Or.inr h1
    | some c =>
      simp only [HA.memo, h]
      have hc := hm x c h
      rcases he with he | he
      · right
        rw [he]
        simp only
        rw [h, hc]
      · rw [hc] at he
        exact ih _ _ hm he

theorem HA.fitsQ_query (a : HA Q C Out) (n : ℕ) (hf : a.fitsQ n) (h : ℕ → C) (i : ℕ) (x : Q)
    (hq : a.query h i = some x) : i < n := by
  induction a generalizing n h i with
  | done o => simp [HA.query] at hq
  | ask y k ih =>
    cases n with
    | zero => exact hf.elim
    | succ n =>
      cases i with
      | zero => exact Nat.succ_pos n
      | succ i =>
        simp only [HA.query] at hq
        exact Nat.succ_lt_succ (ih _ n (hf _) _ i hq)

theorem asked_count [Fintype Q] [Fintype C] [Inhabited C] (a : HA Q C Out) (pt : Out → Q)
    (n : ℕ) (hf : a.fitsQ n) (V : Out × C → Prop) :
    (univ.filter fun H : Q → C => V ((a.trF H).2, H (pt (a.trF H).2))).card
        * Fintype.card C ^ (n + 1)
      ≤ (univ.filter fun h : Fin (n + 1) → C =>
          V (((a.final pt).memo fun _ => none).out (strm h)) ∧
          ∃ i : Fin (n + 1), ((a.final pt).memo fun _ => none).query (strm h) i
              = some (pt (((a.final pt).memo fun _ => none).out (strm h)).1) ∧
            (((a.final pt).memo fun _ => none).out (strm h)).2 = h i).card
        * Fintype.card C ^ Fintype.card Q := by
  have hfit := HA.memo_fitsQ _ (fun _ => none) _ (HA.final_fitsQ pt a n hf)
  have hl := lazy_count ((a.final pt).memo fun _ => none) (n + 1)
    (fun t => V t.2 ∧ (pt t.2.1, t.2.2) ∈ t.1) (HA.memo_noRep _ _) hfit
  have hout : ∀ H : Q → C, (((a.final pt).memo fun _ => none).trF H).2
      = ((a.trF H).2, H (pt (a.trF H).2)) := fun H => by
    rw [HA.memo_out _ _ H (fun x c hx => absurd hx (by simp)), HA.final_out]
  have h1 : (univ.filter fun H : Q → C => V ((a.trF H).2, H (pt (a.trF H).2)))
      ⊆ univ.filter fun H : Q → C => (fun t : List (Q × C) × (Out × C) =>
        V t.2 ∧ (pt t.2.1, t.2.2) ∈ t.1) (((a.final pt).memo fun _ => none).trF H) := by
    intro H hH
    have hv := (mem_filter.mp hH).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [hout]
    refine ⟨hv, ?_⟩
    rcases HA.memo_mem (a.final pt) (fun _ => none) H (fun x c hx => absurd hx (by simp)) _
      (HA.final_mem pt a H) with h | h
    · exact h
    · simp at h
  have h2 : (univ.filter fun h : Fin (n + 1) → C => (fun t : List (Q × C) × (Out × C) =>
        V t.2 ∧ (pt t.2.1, t.2.2) ∈ t.1) (((a.final pt).memo fun _ => none).trL (strm h)))
      ⊆ univ.filter fun h : Fin (n + 1) → C =>
          V (((a.final pt).memo fun _ => none).out (strm h)) ∧
          ∃ i : Fin (n + 1), ((a.final pt).memo fun _ => none).query (strm h) i
              = some (pt (((a.final pt).memo fun _ => none).out (strm h)).1) ∧
            (((a.final pt).memo fun _ => none).out (strm h)).2 = h i := by
    intro h hh
    obtain ⟨hv, hmem⟩ := (mem_filter.mp hh).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [HA.trL_out] at hv hmem
    refine ⟨hv, ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    rw [HA.trL_query] at hi
    cases hq : ((a.final pt).memo fun _ => none).query (strm h) i with
    | none => rw [hq] at hi; simp at hi
    | some x =>
      rw [hq] at hi
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
      have hlt := HA.fitsQ_query _ _ hfit _ i x hq
      refine ⟨⟨i, hlt⟩, ?_, ?_⟩
      · rw [hq, hi.1]
      · rw [← hi.2]
        unfold strm
        rw [dif_pos hlt]
  calc _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card h1)
    _ = _ := by convert hl
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card h2)

#print axioms asked_count
