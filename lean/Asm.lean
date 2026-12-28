/-
The two assumptions and the tail term in the form they are assumed in.

`msisSol A Nm B u v`: v = (c, z, y) has A z + y − c·u = 0, c ≠ 0 and norm at most B.
`extG` is the forking extractor as a function: it looks for a query index at which the two
runs give a solution and returns their difference. `fork_ext_sol`: when the forking event
holds its output is an MSIS solution, so Pr[forkExt] ≤ Pr[extG solves MSIS at a uniform key].
`tail_union`: for tweaks that are a function of a seed alone,
  Pr[some seed's tweak is large] ≤ n·Pr over one seed [its tweak is large].
-/
import Hmlwe

open Finset Classical

set_option linter.unusedSectionVars false

section msis
variable {C R L M W Ω Qx Oe : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [Inhabited C] {q : ℕ}

/-- (c, z, y) is a nonzero short solution for [A | I | −u]. -/
def msisSol (A : L →ₗ[R] M) (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (u : M) (v : R × L × M) :
    Prop :=
  A v.2.1 + v.2.2 - v.1 • u = 0 ∧ v.1 ≠ 0 ∧ Nm (v.2.1, v.2.2) ≤ B

/-- The difference of the two runs' candidates, for the query index i. -/
noncomputable def forkOut (sol : Ω → Oe → W × L × M) (a : Ω → HA Qx C Oe) (ch : C → R)
    (y : (Ω × (Fin q → C)) × C) (i : Fin q) : R × L × M :=
  (ch (y.1.2 i) - ch y.2,
    (sol y.1.1 ((a y.1.1).out (strm y.1.2))).2.1
      - (sol y.1.1 ((a y.1.1).out (strm (Function.update y.1.2 i y.2)))).2.1,
    (sol y.1.1 ((a y.1.1).out (strm y.1.2))).2.2
      - (sol y.1.1 ((a y.1.1).out (strm (Function.update y.1.2 i y.2)))).2.2)

theorem forkSolG_out (sol : Ω → Oe → W × L × M) (a : Ω → HA Qx C Oe) (t : Ω → M) (ch : C → R)
    (A : L →ₗ[R] M) (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (i : Fin q)
    (y : (Ω × (Fin q → C)) × C)
    (h : forkSolG sol a t ch A Nm B i y.1 (y.1.1, Function.update y.1.2 i y.2)) :
    msisSol A Nm (B + B) (t y.1.1) (forkOut sol a ch y i) := by
  unfold forkSolG at h
  simp only [Function.update_self] at h
  exact h

/-- The extractor: the first index that gives a solution, and 0 if there is none. -/
noncomputable def extG (sol : Ω → Oe → W × L × M) (a : Ω → HA Qx C Oe) (t : Ω → M) (ch : C → R)
    (A : L →ₗ[R] M) (Nm : AddGroupSeminorm (L × M)) (B : ℝ) (y : (Ω × (Fin q → C)) × C) :
    R × L × M :=
  if h : ∃ i : Fin q, msisSol A Nm (B + B) (t y.1.1) (forkOut sol a ch y i)
  then forkOut sol a ch y (Classical.choose h) else 0

theorem fork_ext_sol (pt : Ω → Oe → Qx) (sol : Ω → Oe → W × L × M) (a : Ω → HA Qx C Oe)
    (t : Ω → M) (ch : C → R) (A : L →ₗ[R] M) (up : W → M) (Nm : AddGroupSeminorm (L × M))
    (B : ℝ) (y : (Ω × (Fin q → C)) × C)
    (h : ∃ i : Fin q, winsG pt sol a t ch A up Nm B i y.1
      ∧ forkSolG sol a t ch A Nm B i y.1 (y.1.1, Function.update y.1.2 i y.2)) :
    msisSol A Nm (B + B) (t y.1.1) (extG sol a t ch A Nm B y) := by
  obtain ⟨i, -, hi⟩ := h
  have hex : ∃ i : Fin q, msisSol A Nm (B + B) (t y.1.1) (forkOut sol a ch y i) :=
    ⟨i, forkSolG_out sol a t ch A Nm B i y hi⟩
  unfold extG
  rw [dif_pos hex]
  exact Classical.choose_spec hex

end msis

section tail
variable {α β S : Type} [Fintype α] [Fintype β] [Fintype S]

theorem seed_at (n : ℕ) (i : Fin n) (P : S → Prop) :
    (univ.filter fun f : Fin n → S => P (f i)).card * Fintype.card S
      = (univ.filter P).card * Fintype.card (Fin n → S) := by
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin n → S => f i) (t := univ)
    (fun _ _ => mem_univ _), sum_mul]
  have hfib : ∀ c : S, ((univ.filter fun f : Fin n → S => P (f i)).filter
      fun f => f i = c).card * Fintype.card S
      = if P c then Fintype.card (Fin n → S) else 0 := by
    intro c
    by_cases hc : P c
    · rw [if_pos hc]
      have h := fiber_indep (fun f : Fin n → S => f i) (fun f c' => Function.update f i c')
        (fun f c' => Function.update_self _ _ _) (fun f c' c'' => by simp)
        (fun f => by simp) (fun _ => True) (fun _ _ => Iff.rfl) c
      have e : ((univ.filter fun f : Fin n → S => P (f i)).filter fun f => f i = c)
          = univ.filter fun f : Fin n → S => f i = c ∧ True := by
        ext f
        simp only [mem_filter, mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
      rw [e]
      have h' : (univ.filter fun _ : Fin n → S => True).card = Fintype.card (Fin n → S) := by
        simp
      rw [← h']
      convert h
    · rw [if_neg hc]
      have e : ((univ.filter fun f : Fin n → S => P (f i)).filter fun f => f i = c) = ∅ := by
        ext f
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        exact fun h h' => hc (h' ▸ h)
      rw [e]
      simp
  rw [sum_congr rfl fun c _ => hfib c, ← sum_filter, sum_const, smul_eq_mul]

theorem seed_union (n : ℕ) (P : S → Prop) :
    (univ.filter fun f : Fin n → S => ∃ i, P (f i)).card * Fintype.card S
      ≤ n * (univ.filter P).card * Fintype.card (Fin n → S) := by
  have h1 : (univ.filter fun f : Fin n → S => ∃ i, P (f i)).card
      ≤ ∑ i : Fin n, (univ.filter fun f : Fin n → S => P (f i)).card := by
    have e : (univ.filter fun f : Fin n → S => ∃ i, P (f i))
        = univ.biUnion fun i : Fin n => univ.filter fun f : Fin n → S => P (f i) := by
      ext f; simp
    rw [e]
    exact card_biUnion_le
  calc _ ≤ (∑ i : Fin n, (univ.filter fun f : Fin n → S => P (f i)).card) * Fintype.card S :=
        Nat.mul_le_mul_right _ h1
    _ = ∑ i : Fin n, (univ.filter P).card * Fintype.card (Fin n → S) := by
        rw [sum_mul]; exact sum_congr rfl fun i _ => seed_at n i P
    _ = _ := by simp [mul_assoc]

/-- A property of one of n uniform seeds, in a run with other randomness. -/
theorem tail_union [Nonempty S] (n : ℕ) (P : S → Prop) :
    ((univ.filter fun p : α × (β × (Fin n → S)) => ∃ i, P (p.2.2 i)).card : ℝ)
        / Fintype.card (α × (β × (Fin n → S)))
      ≤ n * ((univ.filter P).card : ℝ) / Fintype.card S := by
  have e : (univ.filter fun p : α × (β × (Fin n → S)) => ∃ i, P (p.2.2 i))
      = (univ : Finset α) ×ˢ ((univ : Finset β) ×ˢ
        (univ.filter fun f : Fin n → S => ∃ i, P (f i))) := by
    ext ⟨x, y, f⟩; simp
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hu : ((univ.filter fun f : Fin n → S => ∃ i, P (f i)).card : ℝ) * Fintype.card S
      ≤ n * (univ.filter P).card * Fintype.card (Fin n → S) := by
    exact_mod_cast seed_union n P
  rw [e, card_product, card_product, card_univ, card_univ]
  simp only [Fintype.card_prod, Nat.cast_mul]
  by_cases hT : (Fintype.card α : ℝ) * (Fintype.card β * Fintype.card (Fin n → S)) = 0
  · rw [hT, div_zero]; positivity
  · have hTp : (0 : ℝ) < Fintype.card α * (Fintype.card β * Fintype.card (Fin n → S)) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hT)
    rw [div_le_div_iff₀ hTp hS]
    have hab : (0 : ℝ) ≤ Fintype.card α * Fintype.card β := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hu hab]

end tail

section ev
variable {R L M W Msg MsgB Rho Ch Coin Ω0 S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The forking extractor of `forkExt` as a function of the uniform key and the randomness. -/
noncomputable def extU (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) [Inhabited Ch]
    (Qn : ℕ) (y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin Qn → Ch)) × Ch) : R × L × M :=
  extG (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1,
          fzT A p rt rnd up ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1) oc.1))
    (uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a) (fun ω => ω.1) ch A Nm Br y

theorem forkExt_sol (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) [Inhabited Ch]
    (Qn : ℕ) (y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin Qn → Ch)) × Ch)
    (h : forkExt ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a Qn y) :
    msisSol A Nm (Br + Br) y.1.1.1 (extU ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a Qn y):= by
  unfold forkExt at h
  unfold extU
  have h2 := fork_ext_sol (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (ptH ns (fkT enc ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1)) (fwT A p rt rnd (pkU A (s'
          ω.2.1.1) (e' ω.2.1.1) ω.1)) oc.1,
          fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1))
    (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1,
          fzT A p rt rnd up ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1) oc.1))
    (uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a) (fun ω => ω.1) ch A up Nm Br y h
  exact h2

/-- The Hint-MLWE distinguisher for tweaks (sP, eP) that are functions of ρ: from a key, the
samples, an oracle and the seeds' ρ it runs the reduction and the adversary. No secret. -/
def distD [Inhabited Ch] (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sP : Rho → L) (eP : Rho → M) (ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (key : M)
    (smp : ℕ → Ch × L × M) (H : (M × MsgB) × (W ⊕ Fin ns) → Ch) (ρs : ℕ → Rho) : Prop :=
  hintEv ch A p rt rnd up Nm Br enc key (pkU A sP eP key) sP ns
    (ovr H (hintS ch A p rt rnd ns w0 key smp H
      (toSA A p rt rnd enc key ρ0 (pkU A sP eP key) sP step ok ρs (a key) [] [])).2)
    (hintS ch A p rt rnd ns w0 key smp H
      (toSA A p rt rnd enc key ρ0 (pkU A sP eP key) sP step ok ρs (a key) [] [])).1

/-- With public tweaks `gameEvS` is `distD` on Hint-MLWE's samples. -/
theorem gameEvS_dist [Inhabited Ch] (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ)
    (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho) (step : Rho → Rho → Rho)
    (ok : List Rho → Rho → Prop) (sk : Ω0 → L) (e0 : Ω0 → M)
    (sP : Rho → L) (eP : Rho → M) (γ : Coin → L × M) (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (key : M)
    (y : (((M × MsgB) × (W ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))
      × (Fin ns → Ch)) :
    gameEvS ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a
        key y
      ↔ distD ch A p rt rnd up Nm Br enc ρ0 step ok sP eP ns w0 a key
        (hsmp ch (sk y.1.2.1.1) (e0 y.1.2.1.1) γ (str c0 ns y.1.2.2) (strm y.2)) y.1.1
        (str ρ0 n (g ∘ y.1.2.1.2)) :=
  Iff.rfl

end ev

section inv
variable {Q C Rho Sg Msg MsgB Out Coin : Type}

/-- A property of handles that every child made from handles with it has, holds of every
handle a run of at most m tweak requests issues. -/
theorem runGen_inv (sys : Sys Q C Rho Sg Msg Coin) (ans : List Rho → Q → C)
    (sg : Rho → Msg → Coin → Sg) (P : Rho → Prop) (n : ℕ)
    (hch : ∀ I par, I.length < n → sys.ok I par → (∀ ρ ∈ I, P ρ) → P (sys.child I par))
    (a : Adv Q C Rho Sg Msg Out) (I : List Rho) (j : ℕ) (Ms : List (Msg × Rho)) (m : ℕ)
    (hN : I.length + m ≤ n) (hfit : a.fits m) (hI : ∀ ρ ∈ I, P ρ) :
    ∀ ρ ∈ (runGen sys ans sg a I j Ms).2.1, P ρ := by
  induction a generalizing I j Ms m with
  | done o => exact hI
  | hash x k ih => exact ih _ I j Ms m hN (hfit _) hI
  | rand par k ih =>
    simp only [runGen]
    cases m with
    | zero => exact hfit.elim
    | succ m =>
      by_cases ho : sys.ok I par
      · simp only [ho, ↓reduceIte]
        refine ih _ _ j Ms m (by simp only [List.length_cons]; omega) (hfit _) ?_
        intro ρ hρ
        rcases List.mem_cons.mp hρ with rfl | hρ
        · exact hch I par (by omega) ho hI
        · exact hI ρ hρ
      · simp only [ho, ↓reduceIte]
        exact ih _ I j Ms (m + 1) hN (Adv.fits_succ _ _ (hfit _)) hI
  | sign μ ρ' k ih =>
    simp only [runGen]
    split_ifs
    · exact ih _ I (j + 1) _ m hN (hfit _) hI
    · exact ih _ I j Ms m hN (hfit _) hI

end inv

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

open Polynomial in
/-- `hd_le_hmlwe` for tweaks (sP, eP) that are functions of ρ, with Pr[forkExt] replaced by
the success of the solver `extU` at a uniform key and the tweak term by n times the tail of
one tweak. A child's tweak is its parent's plus a fresh one and `ok` lets a handle of level
below D have children, so a handle's tweak is at most D fresh ones and the bounds are D·bs
and D·be. -/
theorem hd_final (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (lvl : Rho → ℕ) (D : ℕ)
    (hbs : 0 ≤ bs) (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP (step a b) = sP a + sP b) (heP : ∀ a b, eP (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0) (he0 : eP ρ0 = 0) (hlvl : ∀ a b, lvl (step a b) = lvl a + 1)
    (hok : ∀ I par, ok I par → (par = ρ0 ∨ par ∈ I) ∧ lvl par < D)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (a : MV q (Fin k × Fin N) → Adv (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hfit : ∀ key, (a key).fits n) (hq : ∀ key, (a key).asks qh)
    (hs : ∀ key, (a key).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch) :
    (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × List Rho × List (Msg × Rho) =>
          (o.1.2.1 = ρ0 ∨ o.1.2.1 ∈ o.2.1) ∧ (o.1.1, o.1.2.1) ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A sP eP (t p.2.1.1) o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runReal (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step ok
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (a (t p.2.1.1)) [] 0 [])) : ℝ)
        / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              ((B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              + (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
              y.1.1.1 (extU ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
          / Fintype.card S
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  have h := hd_le_hmlwe (τ := τ) g ch hch A B (D * bs) (D * be) hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk (fun _ => sP) (fun _ => eP) step ok γ c0 n ns qh m mc x0 a hpk0 hm hmc (fun _ => by rw [hs0, he0, norm_zero, norm_zero]; exact ⟨mul_nonneg (Nat.cast_nonneg _) hbs, mul_nonneg (Nat.cast_nonneg _) hbe⟩) hfit hq hs e0 ht w0 hinj
  have hF : ((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              forkExt ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (qh + ns + 1) y).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)
      ≤ ((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              ((B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              + (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
              y.1.1.1 (extU ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch) := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.monotone_filter_right _ fun y _ hy => forkExt_sol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy))) (by positivity)
  have hT : (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
            × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
          ∃ ρ ∈ (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
              (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
              sP step ok (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1
              (a (t p.2.1.1)) [] 0 []).2.1,
            D * bs < ‖sP ρ‖ ∨ D * be < ‖eP ρ‖) : ℝ)
          / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
              ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
          / Fintype.card S := by
    have h3 := tail_union (α := MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch) (β
      := Ω0 × (Fin ns → Coin)) n
      (fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖)
    unfold countRuns allRuns
    rw [Fintype.card_subtype]
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (t := Finset.univ.filter fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) →
        Ch)
            × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
          ∃ i, bs < ‖sP (g (p.2.2 i))‖ ∨ be < ‖eP (g (p.2.2 i))‖) ?_)) (by positivity))
      (by convert h3)
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hsm
    push Not at hsm
    obtain ⟨ρ, hρ, hbig⟩ := hp
    rw [runSim_gen] at hρ
    have hinv := runGen_inv _ _ _
      (fun ρ => ‖sP ρ‖ ≤ lvl ρ * bs ∧ ‖eP ρ‖ ≤ lvl ρ * be ∧ lvl ρ ≤ D) n
      (fun I par hI ho hall => by
        obtain ⟨hpar, hl⟩ := hok I par ho
        have hc : Sys.child (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
              (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
              sP step ok (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) I par
            = step par (g (p.2.2 ⟨I.length, hI⟩)) := by
          simp [Sys.child, sysS, schemeSys, str, hI]
        have hsmall := hsm ⟨I.length, hI⟩
        have hP : ‖sP par‖ ≤ lvl par * bs ∧ ‖eP par‖ ≤ lvl par * be := by
          rcases hpar with rfl | hpar
          · rw [hs0, he0, norm_zero, norm_zero]
            exact ⟨by positivity, by positivity⟩
          · exact ⟨(hall par hpar).1, (hall par hpar).2.1⟩
        rw [hc, hsP, heP, hlvl]
        refine ⟨?_, ?_, hl⟩
        · have := norm_add_le (sP par) (sP (g (p.2.2 ⟨I.length, hI⟩)))
          push_cast
          nlinarith [hP.1, hsmall.1]
        · have := norm_add_le (eP par) (eP (g (p.2.2 ⟨I.length, hI⟩)))
          push_cast
          nlinarith [hP.2, hsmall.2])
      (a (t p.2.1.1)) [] 0 [] n (by simp) (hfit _)
      (fun ρ hρ => absurd hρ List.not_mem_nil) ρ hρ
    have hD : (lvl ρ : ℝ) ≤ D := by exact_mod_cast hinv.2.2
    rcases hbig with hb | hb
    · nlinarith [hinv.1, mul_le_mul_of_nonneg_right hD hbs]
    · nlinarith [hinv.2.1, mul_le_mul_of_nonneg_right hD hbe]
  have hs2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (qh + ns + 1)))
  linarith [h, hs2, hT]

end final

#print axioms fork_ext_sol
#print axioms tail_union
#print axioms hd_final
#print axioms runGen_inv
