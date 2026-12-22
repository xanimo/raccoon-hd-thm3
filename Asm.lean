/-
The two assumptions and the tail term in the form they are assumed in.

`msisSol A Nm B u v`: v = (c, z, y) has A z + y − c·u = 0, c ≠ 0 and norm at most B.
`extG` is the forking extractor as a function: it looks for a query index at which the two
runs give a solution and returns their difference. `fork_ext_sol`: when the forking event
holds its output is an MSIS solution, so Pr[forkExt] ≤ Pr[extG solves MSIS at a uniform key].
`tail_union`: for tweaks that are a function of a seed alone,
  Pr[an issued tweak is large] ≤ n·Pr over one seed [its tweak is large].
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
variable {R L M W Msg Rho Ch Coin Ω0 S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The forking extractor of `forkExt` as a function of the uniform key and the randomness. -/
noncomputable def extU (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Rho → Msg) (ρ0 : Rho) (g : S → Rho)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × Msg × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) [Inhabited Ch]
    (Qn : ℕ) (y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin Qn → Ch)) × Ch) : R × L × M :=
  extG (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1,
          fzT A p rt rnd up ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1) oc.1))
    (uniB ch A p rt rnd enc ρ0 g sk e0 s' e' γ c0 n ns w0 a) (fun ω => ω.1) ch A Nm Br y

theorem forkExt_sol (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Rho → Msg) (ρ0 : Rho) (g : S → Rho)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × Msg × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) [Inhabited Ch]
    (Qn : ℕ) (y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin Qn → Ch)) × Ch)
    (h : forkExt ch A p rt rnd up Nm Br enc ρ0 g sk e0 s' e' γ c0 n ns w0 a Qn y) :
    msisSol A Nm (Br + Br) y.1.1.1 (extU ch A p rt rnd up Nm Br enc ρ0 g sk e0 s' e' γ c0 n ns w0 a Qn y):= by
  unfold forkExt at h
  unfold extU
  have h2 := fork_ext_sol (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (ptH ns (fkT enc ω.1) (fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1)) oc.1,
          fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1))
    (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1,
          fzT A p rt rnd up ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1) oc.1))
    (uniB ch A p rt rnd enc ρ0 g sk e0 s' e' γ c0 n ns w0 a) (fun ω => ω.1) ch A up Nm Br y h
  exact h2

/-- The Hint-MLWE distinguisher for tweaks (sP, eP) that are functions of ρ: from a key, the
samples, an oracle and the seeds' ρ it runs the reduction and the adversary. No secret. -/
def distD [Inhabited Ch] (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Rho → Msg) (ρ0 : Rho)
    (sP : Rho → L) (eP : Rho → M) (ns : ℕ) (w0 : W)
    (a : M → Adv (M × Msg × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (key : M)
    (smp : ℕ → Ch × L × M) (H : (M × Msg) × (W ⊕ Fin ns) → Ch) (ρs : ℕ → Rho) : Prop :=
  hintEv ch A p rt rnd up Nm Br enc key (pkU A sP eP key) sP ns
    (ovr H (hintS ch A p rt rnd ns w0 key smp H
      (toSA A p rt rnd enc key ρ0 (pkU A sP eP key) sP ρs (a key) 0 [])).2)
    (hintS ch A p rt rnd ns w0 key smp H
      (toSA A p rt rnd enc key ρ0 (pkU A sP eP key) sP ρs (a key) 0 [])).1

/-- With public tweaks `gameEvS` is `distD` on Hint-MLWE's samples. -/
theorem gameEvS_dist [Inhabited Ch] (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ)
    (enc : Msg → Rho → Msg) (ρ0 : Rho) (g : S → Rho) (sk : Ω0 → L) (e0 : Ω0 → M)
    (sP : Rho → L) (eP : Rho → M) (γ : Coin → L × M) (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × Msg × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (key : M)
    (y : (((M × Msg) × (W ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))
      × (Fin ns → Ch)) :
    gameEvS ch A p rt rnd up Nm Br enc ρ0 g sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a
        key y
      ↔ distD ch A p rt rnd up Nm Br enc ρ0 sP eP ns w0 a key
        (hsmp ch (sk y.1.2.1.1) (e0 y.1.2.1.1) γ (str c0 ns y.1.2.2) (strm y.2)) y.1.1
        (str ρ0 n (g ∘ y.1.2.1.2)) :=
  Iff.rfl

end ev

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg Rho Ch Ω0 S Coin : Type} [Fintype Rho] [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype Msg] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

open Polynomial in
/-- `hd_le_hmlwe` for tweaks (sP, eP) that are functions of ρ, with Pr[forkExt] replaced by
the success of the solver `extU` at a uniform key and the tweak term by n times the tail of
one tweak. -/
theorem hd_final (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Rho → Msg) (henc : ∀ m m' ρ ρ', enc m ρ = enc m' ρ' → m = m' ∧ ρ = ρ')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ)
    (a : MV q (Fin k × Fin N) → Adv (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N))
      Ch Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω v, (Finset.univ.filter fun y : S => pkU A sP eP (t ω) (g y) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hfit : ∀ key, (a key).fits n) (hq : ∀ key, (a key).asks qh)
    (hs : ∀ key, (a key).signs ns)
    (e0 : Ω0 → MV q (Fin k × Fin N)) (ht : ∀ ω, t ω = A (sk ω) + e0 ω)
    (w0 : MV (q / Pw) (Fin k × Fin N)) (hinj : Function.Injective ch) :
    (countRuns (fun p : (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → Ch)
          × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
        (fun o : (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N)
              × MV (q / Pw) (Fin k × Fin N))) × ℕ × List Msg =>
          (∃ i, i < n ∧ str ρ0 n (g ∘ p.2.2) i = o.1.2.1) ∧ o.1.1 ∉ o.2.2 ∧
          verify (ch ∘ p.1) A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw)
            (pairSemi (Pw : ℝ) (Nat.cast_nonneg _)) B
            (pkU A sP eP (t p.2.1.1) o.1.2.1) o.1.1 o.1.2.2)
          (runReal (schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP (str ρ0 n (g ∘ p.2.2))
            (fun i => γ (str c0 ns p.2.1.2 i))) p.1 (a (t p.2.1.1)) 0 0 [])) : ℝ)
        / allRuns (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              ((B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              + (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
              y.1.1.1 (extU ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × Msg) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × Msg) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × Msg) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × Msg) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
          / Fintype.card S
        + (((qh * m * n : ℕ) : ℝ) + 2 * (((n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  have h := hd_le_hmlwe (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk (fun _ => sP) (fun _ => eP) γ c0 n ns qh m mc a hpk0 hm hmc hfit hq hs e0 ht w0 hinj
  have hF : ((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              forkExt ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (qh + ns + 1) y).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)
      ≤ ((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              msisSol A (pairSemi (q' := q) (1 : ℝ) zero_le_one)
              ((B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
              + (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N)))
              y.1.1.1 (extU ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 a (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch) := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.monotone_filter_right _ fun y _ hy => forkExt_sol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy))) (by positivity)
  have hT : (countRuns (fun p : (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → Ch)
            × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
          ∃ i : Fin n, bs < ‖sP (g (p.2.2 i))‖ ∨ be < ‖eP (g (p.2.2 i))‖) : ℝ)
          / allRuns (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N)) Ch
              ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
          / Fintype.card S := by
    have h3 := tail_union (α := MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N) → Ch) (β := Ω0 × (Fin ns → Coin)) n
      (fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖)
    unfold countRuns allRuns
    rw [Fintype.card_subtype]
    convert h3
  have hs2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (qh + ns + 1)))
  linarith [h, hs2, hT]

end final

#print axioms fork_ext_sol
#print axioms tail_union
#print axioms hd_final
