/-
The hint-form programmed game as a hash-only algorithm.

`toHAh` is the adversary and the signer of `runH` as one algorithm that asks the oracle
(`toHAh_run`), with at most q + m queries (`toHAh_fitsQ`). `comp_countH`: the game over a
uniform oracle against q + N uniform answers, as `comp_count` is for `progSys`.
-/
import Hop

open Finset Classical

variable {Kq W C Sg Msg Coin Out : Type}

noncomputable def toHAh (key : Msg → Kq) (Wh : Coin → C → W) (sgh : Coin → C → Sg) (N : ℕ)
    (w0 : W) (cs : ℕ → Coin) :
    SA Kq W C Sg Msg Out → ℕ → (ℕ → W) → List Msg
      → HA (Kq × (W ⊕ Fin N)) C ((Out × ℕ × List Msg) × (ℕ → W))
  | .done o, n, wc, M => .done ((o, n, M), wc)
  | .hash κ w k, n, wc, M =>
    .ask (κ, swp wc N n (.inl w)) fun c => toHAh key Wh sgh N w0 cs (k c) n wc M
  | .sign μ k, n, wc, M =>
    .ask (key μ, dpt N w0 n) fun c =>
      toHAh key Wh sgh N w0 cs (k (some (sgh (cs n) c))) (n + 1)
        (Function.update wc n (Wh (cs n) c)) (μ :: M)

theorem toHAh_run (key : Msg → Kq) (Wh : Coin → C → W) (sgh : Coin → C → Sg) (N : ℕ)
    (w0 : W) (cs : ℕ → Coin) (H : Kq × (W ⊕ Fin N) → C) (a : SA Kq W C Sg Msg Out) (n : ℕ)
    (wc : ℕ → W) (M : List Msg) :
    ((toHAh key Wh sgh N w0 cs a n wc M).trF H).2 = runH key Wh sgh N w0 cs H a n wc M := by
  induction a generalizing n wc M with
  | done o => rfl
  | hash κ w k ih =>
    simp only [toHAh, HA.trF, runH]
    exact ih _ n wc M
  | sign μ k ih =>
    simp only [toHAh, HA.trF, runH]
    exact ih _ (n + 1) _ (μ :: M)

theorem toHAh_fitsQ (key : Msg → Kq) (Wh : Coin → C → W) (sgh : Coin → C → Sg) (N : ℕ)
    (w0 : W) (cs : ℕ → Coin) (a : SA Kq W C Sg Msg Out) (q m n : ℕ) (wc : ℕ → W)
    (M : List Msg) (hq : a.asks q) (hf : a.fits m) :
    (toHAh key Wh sgh N w0 cs a n wc M).fitsQ (q + m) := by
  induction a generalizing q m n wc M with
  | done o => trivial
  | hash κ w k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      simp only [toHAh]
      rw [show q + 1 + m = (q + m) + 1 by omega]
      exact fun c => ih c q m n wc M (hq c) (hf c)
  | sign μ k ih =>
    cases m with
    | zero => exact hf.elim
    | succ m =>
      simp only [toHAh]
      exact fun c => ih _ q m _ _ _ (hq _) (hf _)

/-- The hint-form game over a uniform oracle against q + N uniform answers. -/
theorem comp_countH [Fintype Kq] [Fintype W] [Fintype C] [Inhabited C] (key : Msg → Kq)
    (Wh : Coin → C → W) (sgh : Coin → C → Sg) (N q : ℕ) (w0 : W) (cs : ℕ → Coin)
    (a : SA Kq W C Sg Msg Out) (P : (Out × ℕ × List Msg) × (ℕ → W) → Prop) (hq : a.asks q)
    (hf : a.fits N) :
    (univ.filter fun H : Kq × (W ⊕ Fin N) → C =>
        P (runH key Wh sgh N w0 cs H a 0 (fun _ => w0) [])).card
        * Fintype.card C ^ (q + N)
      = (univ.filter fun h : Fin (q + N) → C =>
          P (((toHAh key Wh sgh N w0 cs a 0 (fun _ => w0) []).memo fun _ => none).out
            (strm h))).card
        * Fintype.card C ^ Fintype.card (Kq × (W ⊕ Fin N)) := by
  have h := lazy_count ((toHAh key Wh sgh N w0 cs a 0 (fun _ => w0) []).memo fun _ => none)
    (q + N) (fun t => P t.2) (HA.memo_noRep _ _)
    (HA.memo_fitsQ _ _ _ (toHAh_fitsQ key Wh sgh N w0 cs a q N 0 _ [] hq hf))
  have e : ∀ H : Kq × (W ⊕ Fin N) → C,
      (((toHAh key Wh sgh N w0 cs a 0 (fun _ => w0) []).memo fun _ => none).trF H).2
        = runH key Wh sgh N w0 cs H a 0 (fun _ => w0) [] := fun H => by
    rw [HA.memo_out _ _ H (fun x c hx => absurd hx (by simp)), toHAh_run]
  simp only [e, HA.trL_out] at h
  convert h

#print axioms comp_countH
