/-
The cost of the extractor, counted in runs of the reduction and in hash queries.

`ext2` of Ext.lean is a function of the tree `a ω`. `ext2R` is the same extractor written
against `run`, which gives the transcript and output of one run for a tuple of hash answers,
and `ext2_eq` says `ext2` is `ext2R` with `run` the tree's run. `ext2R_two`: `ext2R` reads
`run` at the tuple it is given and, when that run has a fork index, at the tuple with one
answer replaced, and nowhere else, so the extractor is two runs. `HA.trL_length_le`: a run of
a tree that asks at most n times has a transcript of at most n queries. `extU2_runs` and
`uniB_run_le`: `extU2` of `hd_final2` is `ext2R` over runs of the reduction `uniB`, and a run
has at most qh + ns + 1 hash queries for an adversary that asks the hash qh times and for ns
signatures. `Adv.deep_of`: a path of that adversary's tree has at
most qh + n + ns nodes, with n the tweaks it asks for.
-/
import Ext

open Finset Classical

set_option linter.unusedSectionVars false

section two
variable {C R L M W Ω Qx Oe : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [Inhabited C] {q : ℕ}

/-- The place in a transcript of the hash point of the run's output. -/
noncomputable def idxT (pt : Oe → Qx) (T : List (Qx × C) × Oe) : Option (Fin q) :=
  if h : ∃ i : Fin q, (T.1[(i : ℕ)]?).map Prod.fst = some (pt T.2)
  then some (Classical.choose h) else none

theorem forkIdx_trL (pt : Ω → Oe → Qx) (a : Ω → HA Qx C Oe) (x : Ω × (Fin q → C)) :
    forkIdx pt a x = idxT (pt x.1) ((a x.1).trL (strm x.2)) := by
  have e : ∀ i : Fin q, (((a x.1).trL (strm x.2)).1[(i : ℕ)]?).map Prod.fst
      = (a x.1).query (strm x.2) i := by
    intro i
    rw [HA.trL_query, Option.map_map]
    cases (a x.1).query (strm x.2) i <;> rfl
  unfold forkIdx idxT
  simp only [e, HA.trL_out]

/-- The extractor against `run`, which gives a run's transcript and output for a tuple of
hash answers. -/
noncomputable def ext2R (pt : Oe → Qx) (sol : Oe → W × L × M) (ch : C → R) (h : Fin q → C)
    (c : C) (run : (Fin q → C) → List (Qx × C) × Oe) : R × L × M :=
  match (idxT pt (run h) : Option (Fin q)) with
  | some i => (ch (h i) - ch c,
      (sol (run h).2).2.1 - (sol (run (Function.update h i c)).2).2.1,
      (sol (run h).2).2.2 - (sol (run (Function.update h i c)).2).2.2)
  | none => 0

theorem ext2_eq (pt : Ω → Oe → Qx) (sol : Ω → Oe → W × L × M) (a : Ω → HA Qx C Oe)
    (ch : C → R) (y : (Ω × (Fin q → C)) × C) :
    ext2 pt sol a ch y
      = ext2R (pt y.1.1) (sol y.1.1) ch y.1.2 y.2 (fun h => (a y.1.1).trL (strm h)) := by
  unfold ext2 ext2R
  rw [forkIdx_trL]
  cases (idxT (pt y.1.1) ((a y.1.1).trL (strm y.1.2)) : Option (Fin q)) with
  | none => rfl
  | some i => simp only [forkOut, HA.trL_out]

/-- The extractor reads `run` at h and, when that run has a fork index i, at h with the i-th
answer replaced by c. -/
theorem ext2R_two (pt : Oe → Qx) (sol : Oe → W × L × M) (ch : C → R) (h : Fin q → C) (c : C)
    (run run' : (Fin q → C) → List (Qx × C) × Oe) (h1 : run h = run' h)
    (h2 : ∀ i : Fin q, idxT pt (run h) = some i →
      run (Function.update h i c) = run' (Function.update h i c)) :
    ext2R pt sol ch h c run = ext2R pt sol ch h c run' := by
  unfold ext2R
  rw [← h1]
  cases hi : (idxT pt (run h) : Option (Fin q)) with
  | none => rfl
  | some i => simp only [h2 i hi]

end two

section len
variable {Q C Out : Type}

/-- A run of a tree that asks at most n times has at most n queries. -/
theorem HA.trL_length_le (a : HA Q C Out) (h : ℕ → C) (n : ℕ) (hf : a.fitsQ n) :
    (a.trL h).1.length ≤ n := by
  induction a generalizing h n with
  | done o => simp [HA.trL]
  | ask x k ih =>
    cases n with
    | zero => exact hf.elim
    | succ n =>
      simp only [HA.trL, List.length_cons]
      exact Nat.succ_le_succ (ih _ _ n (hf _))

end len

section bh
variable {Kq W C Sg Msg Out Coin : Type}

/-- `bH` of an algorithm with q hash queries and m signatures asks at most q + m + 1 times. -/
theorem bH_fitsQ (key : Msg → Kq) (Wh : Coin → C → W) (sgh : Coin → C → Sg) (N : ℕ) (w0 : W)
    (cs : ℕ → Coin) (fk : (Out × ℕ × List Msg) × (ℕ → W) → Kq)
    (fw : (Out × ℕ × List Msg) × (ℕ → W) → W) (a : SA Kq W C Sg Msg Out) (q m n : ℕ)
    (wc : ℕ → W) (M : List Msg) (mm : Kq × (W ⊕ Fin N) → Option C)
    (hq : a.asks q) (hm : a.fits m) :
    (bH key Wh sgh N w0 cs fk fw a n wc M mm).fitsQ (q + m + 1) := by
  induction a generalizing q m n wc M mm with
  | done o =>
    simp only [bH]
    cases mm (ptH N fk fw ((o, n, M), wc)) with
    | some c => trivial
    | none => exact fun _ => trivial
  | hash κ w k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      simp only [bH]
      have e : q + 1 + m + 1 = (q + m + 1) + 1 := by omega
      rw [e]
      cases mm (κ, swp wc N n (.inl w)) with
      | some c => exact HA.fitsQ_succ _ _ (ih c q m n wc M mm (hq c) (hm c))
      | none => exact fun c => ih c q m n wc M _ (hq c) (hm c)
  | sign μ k ih =>
    cases m with
    | zero => exact hm.elim
    | succ m =>
      simp only [bH]
      cases mm (key μ, dpt N w0 n) with
      | some c => exact HA.fitsQ_succ _ _ (ih _ q m (n + 1) _ (μ :: M) mm (hq _) (hm _))
      | none => exact fun c => ih _ q m (n + 1) _ (μ :: M) _ (hq _) (hm _)

end bh

section adv
variable {Q C Rho Sg Msg MsgB Out : Type}

/-- Every path has at most m nodes that ask something. -/
def Adv.deep : Adv Q C Rho Sg Msg Out → ℕ → Prop
  | .done _, _ => True
  | .hash _ _, 0 => False
  | .hash _ k, m + 1 => ∀ c, (k c).deep m
  | .rand _ _, 0 => False
  | .rand _ k, m + 1 => ∀ ρ, (k ρ).deep m
  | .sign _ _ _, 0 => False
  | .sign _ _ k, m + 1 => ∀ o, (k o).deep m

/-- A tree with q hash queries, n tweaks and m signatures on a path has paths of at most
q + n + m nodes. -/
theorem Adv.deep_of (a : Adv Q C Rho Sg Msg Out) (q n m : ℕ) (hq : a.asks q) (hn : a.fits n)
    (hm : a.signs m) : a.deep (q + n + m) := by
  induction a generalizing q n m with
  | done o => trivial
  | hash x k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      have e : q + 1 + n + m = (q + n + m) + 1 := by omega
      rw [e]
      exact fun c => ih c q n m (hq c) (hn c) (hm c)
  | rand par k ih =>
    cases n with
    | zero => exact hn.elim
    | succ n =>
      have e : q + (n + 1) + m = (q + n + m) + 1 := by omega
      rw [e]
      exact fun ρ => ih ρ q n m (hq ρ) (hn ρ) (hm ρ)
  | sign μ ρ k ih =>
    cases m with
    | zero => exact hm.elim
    | succ m => exact fun o => ih o q n m (hq o) (hn o) (hm o)

end adv

section red
variable {R L M W Msg MsgB Rho Ch Coin Ω0 S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The reduction asks the hash at most qh + ns + 1 times in a run. -/
theorem uniB_fitsQ (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (qh : ℕ)
    (hq : ∀ key, (a key).asks qh) (hs : ∀ key, (a key).signs ns)
    (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) :
    (uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a ω).fitsQ (qh + ns + 1) := by
  unfold uniB bHΩ
  exact bH_fitsQ _ _ _ _ _ _ _ _ _ qh ns 0 _ [] _
    (toSA_asks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hq _))
    (toSA_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hs _))

/-- A run of the reduction has at most qh + ns + 1 hash queries. -/
theorem uniB_run_le (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (qh : ℕ)
    (hq : ∀ key, (a key).asks qh) (hs : ∀ key, (a key).signs ns)
    (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) (h : ℕ → Ch) :
    ((uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a ω).trL h).1.length
      ≤ qh + ns + 1 :=
  HA.trL_length_le _ h _
    (uniB_fitsQ ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a qh hq hs ω)

/-- `extU2` is `ext2R` over runs of the reduction: two runs. -/
theorem extU2_runs (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho)
    (g : S → Rho) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (sk : Ω0 → L)
    (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) [Inhabited Ch]
    (Qn : ℕ) (y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin Qn → Ch)) × Ch) :
    extU2 ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a Qn y
      = ext2R
        (fun oc => (ptH ns (fkT enc y.1.1.1
              (pkU A (s' y.1.1.2.1.1) (e' y.1.1.2.1.1) y.1.1.1))
            (fwT A p rt rnd (pkU A (s' y.1.1.2.1.1) (e' y.1.1.2.1.1) y.1.1.1)) oc.1,
          fwT A p rt rnd (pkU A (s' y.1.1.2.1.1) (e' y.1.1.2.1.1) y.1.1.1) oc.1))
        (fun oc => (fwT A p rt rnd (pkU A (s' y.1.1.2.1.1) (e' y.1.1.2.1.1) y.1.1.1) oc.1,
          fzT A p rt rnd up y.1.1.1 (pkU A (s' y.1.1.2.1.1) (e' y.1.1.2.1.1) y.1.1.1)
            (s' y.1.1.2.1.1) oc.1))
        ch y.1.2 y.2
        (fun h => (uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a y.1.1).trL
          (strm h)) := by
  unfold extU2
  exact ext2_eq _ _ _ _ _

end red

#print axioms ext2_eq
#print axioms ext2R_two
#print axioms uniB_run_le
#print axioms extU2_runs
#print axioms Adv.deep_of
