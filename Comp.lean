/-
The programmed game as a hash-only algorithm.

For fixed coins, the adversary together with the signer of `Prog.lean` is an `HA` over the
widened oracle: a hash query goes through the exchange, and a signature asks the oracle at
its dummy point. `HA.memo` answers a repeated query from a table, so the result asks no point
twice and `lazy_count` applies. `comp_count`: over a uniform oracle the run of the programmed
game has the law of that algorithm's output on q + N uniform answers, which is the form
`Fork.lean` counts in.
-/
import Prog
import Lazy

open Classical Finset

variable {Q C Out : Type}

/-- Answers a query it has asked before from the table m. -/
noncomputable def HA.memo : HA Q C Out → (Q → Option C) → HA Q C Out
  | .done o, _ => .done o
  | .ask x k, m =>
    match m x with
    | some c => (k c).memo m
    | none => .ask x fun c => (k c).memo (Function.update m x (some c))

theorem HA.memo_out (a : HA Q C Out) (m : Q → Option C) (H : Q → C)
    (hm : ∀ x c, m x = some c → H x = c) : ((a.memo m).trF H).2 = (a.trF H).2 := by
  induction a generalizing m with
  | done o => rfl
  | ask x k ih =>
    cases h : m x with
    | none =>
      simp only [HA.memo, h, HA.trF]
      apply ih
      intro y c hy
      by_cases hyx : y = x
      · rw [hyx, Function.update_self] at hy
        rw [hyx]
        exact Option.some.inj hy
      · rw [Function.update_of_ne hyx] at hy
        exact hm y c hy
    | some c =>
      simp only [HA.memo, h, HA.trF]
      rw [hm x c h]
      exact ih c m hm

theorem HA.memo_avoids (a : HA Q C Out) (m : Q → Option C) (x : Q) (hx : m x ≠ none) :
    (a.memo m).avoids x := by
  induction a generalizing m with
  | done o => trivial
  | ask y k ih =>
    cases h : m y with
    | none =>
      simp only [HA.memo, h, HA.avoids]
      refine ⟨fun e => ?_, fun c => ih c _ ?_⟩
      · rw [e] at h
        exact hx h
      · by_cases hxy : x = y
        · rw [hxy, Function.update_self]
          simp
        · rw [Function.update_of_ne hxy]
          exact hx
    | some c =>
      simp only [HA.memo, h]
      exact ih c m hx

theorem HA.memo_noRep (a : HA Q C Out) (m : Q → Option C) : (a.memo m).noRep := by
  induction a generalizing m with
  | done o => trivial
  | ask x k ih =>
    cases h : m x with
    | none =>
      simp only [HA.memo, h, HA.noRep]
      exact fun c => ⟨HA.memo_avoids _ _ x (by rw [Function.update_self]; simp), ih c _⟩
    | some c =>
      simp only [HA.memo, h]
      exact ih c m

theorem HA.fitsQ_succ (a : HA Q C Out) (n : ℕ) (hf : a.fitsQ n) : a.fitsQ (n + 1) := by
  induction a generalizing n with
  | done o => trivial
  | ask x k ih =>
    cases n with
    | zero => exact hf.elim
    | succ n => exact fun c => ih c n (hf c)

theorem HA.memo_fitsQ (a : HA Q C Out) (m : Q → Option C) (n : ℕ) (hf : a.fitsQ n) :
    (a.memo m).fitsQ n := by
  induction a generalizing m n with
  | done o => trivial
  | ask x k ih =>
    cases n with
    | zero => exact hf.elim
    | succ n =>
      cases h : m x with
      | none =>
        simp only [HA.memo, h]
        exact fun c => ih c _ n (hf c)
      | some c =>
        simp only [HA.memo, h]
        exact HA.fitsQ_succ _ _ (ih c m n (hf c))

variable {Kq W Sg Msg Coin : Type}

/-- The adversary and the programmed signer as one algorithm. The state is the number of
signatures made and the messages asked. -/
noncomputable def toHA (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ)
    (cs : ℕ → Coin) :
    SA Kq W C Sg Msg Out → ℕ → List Msg → HA (Kq × (W ⊕ Fin N)) C (Out × ℕ × List Msg)
  | .done o, n, M => .done (o, n, M)
  | .hash κ w k, n, M =>
    .ask (κ, swp (fun i => Wf (cs i)) N n (.inl w)) fun c => toHA key Wf sg N cs (k c) n M
  | .sign μ k, n, M =>
    .ask (key μ, swp (fun i => Wf (cs i)) N N (.inl (Wf (cs n)))) fun c =>
      toHA key Wf sg N cs (k (some (sg (cs n) c))) (n + 1) (μ :: M)

theorem toHA_run (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ)
    (cs : ℕ → Coin) (H : Kq × (W ⊕ Fin N) → C) (a : SA Kq W C Sg Msg Out) (n : ℕ)
    (M : List Msg) :
    ((toHA key Wf sg N cs a n M).trF H).2
      = runSimP (progSys key Wf sg N cs) H (a.lift N) n n M := by
  induction a generalizing n M with
  | done o => rfl
  | hash κ w k ih =>
    simp only [toHA, HA.trF, SA.lift, runSimP]
    exact ih _ n M
  | sign μ k ih =>
    simp only [toHA, HA.trF, SA.lift, runSimP]
    rw [if_pos (by trivial)]
    exact ih _ (n + 1) (μ :: M)

theorem toHA_fitsQ (key : Msg → Kq) (Wf : Coin → W) (sg : Coin → C → Sg) (N : ℕ)
    (cs : ℕ → Coin) (a : SA Kq W C Sg Msg Out) (q m n : ℕ) (M : List Msg)
    (hq : a.asks q) (hf : a.fits m) : (toHA key Wf sg N cs a n M).fitsQ (q + m) := by
  induction a generalizing q m n M with
  | done o => trivial
  | hash κ w k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      simp only [toHA]
      rw [show q + 1 + m = (q + m) + 1 by omega]
      exact fun c => ih c q m n M (hq c) (hf c)
  | sign μ k ih =>
    cases m with
    | zero => exact hf.elim
    | succ m =>
      simp only [toHA]
      exact fun c => ih _ q m _ _ (hq _) (hf _)

/-- The programmed game over a uniform oracle against q + N uniform answers. -/
theorem comp_count [Fintype Kq] [Fintype W] [Fintype C] [Inhabited C] (key : Msg → Kq)
    (Wf : Coin → W) (sg : Coin → C → Sg) (N q : ℕ) (cs : ℕ → Coin)
    (a : SA Kq W C Sg Msg Out) (P : Out × ℕ × List Msg → Prop) (hq : a.asks q)
    (hf : a.fits N) :
    (univ.filter fun H : Kq × (W ⊕ Fin N) → C =>
        P (runSimP (progSys key Wf sg N cs) H (a.lift N) 0 0 [])).card
        * Fintype.card C ^ (q + N)
      = (univ.filter fun h : Fin (q + N) → C =>
          P (((toHA key Wf sg N cs a 0 []).memo fun _ => none).out (strm h))).card
        * Fintype.card C ^ Fintype.card (Kq × (W ⊕ Fin N)) := by
  have h := lazy_count ((toHA key Wf sg N cs a 0 []).memo fun _ => none) (q + N)
    (fun t => P t.2) (HA.memo_noRep _ _)
    (HA.memo_fitsQ _ _ _ (toHA_fitsQ key Wf sg N cs a q N 0 [] hq hf))
  have e : ∀ H : Kq × (W ⊕ Fin N) → C,
      (((toHA key Wf sg N cs a 0 []).memo fun _ => none).trF H).2
        = runSimP (progSys key Wf sg N cs) H (a.lift N) 0 0 [] := fun H => by
    rw [HA.memo_out _ _ H (fun x c hx => absurd hx (by simp)), toHA_run]
  simp only [e, HA.trL_out] at h
  convert h

#print axioms HA.memo_noRep
#print axioms comp_count
