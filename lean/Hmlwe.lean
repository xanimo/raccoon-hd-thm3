/-
The Hint-MLWE term with the challenges sampled by the challenger.

`hintS u smp` is the hint-form game with key u run on a list of samples (c, z, y): signature i
is `hintSg u c_i z_i y_i` and the oracle is programmed to c_i at its dummy point. It reads no
secret. `hsmp` is the list Hint-MLWE gives on the secret (s, e): c_i and
(c_i·s + r_i, c_i·e + e₂_i). `hint_pre`: with the c_i uniform, a property of the oracle seen
and the run's end has the same probability in `hintS` on `hsmp` as in `hintRun`.
`gameEv_pre` is that for the event of `hd_le_msis`: `gameEvS key` is a function of key, the
samples, the public tweaks and the adversary's own randomness, and
  Pr[gameEvS key] = Pr[gameEv key].
-/
import Pre
import Whole

open Finset Classical

set_option linter.unusedSectionVars false

theorem card_inst {α : Type} (i1 i2 : Fintype α) :
    @Fintype.card α i1 = @Fintype.card α i2 := by
  rw [Subsingleton.elim i1 i2]

theorem ovr_none {Q C : Type} (H : Q → C) : ovr H (fun _ => none) = H := rfl

/-- A count over one coordinate at a time. -/
theorem card_fiber_prod {α Ω β : Type} [Fintype α] [Fintype Ω] [Fintype β]
    (Φ : Ω → α → β → Prop) (Ψ : Ω → α → Prop) (K : ℕ)
    (h : ∀ ω, (univ.filter fun p : α × β => Φ ω p.1 p.2).card
      = (univ.filter fun H : α => Ψ ω H).card * K) :
    (univ.filter fun y : (α × Ω) × β => Φ y.1.2 y.1.1 y.2).card
      = (univ.filter fun x : α × Ω => Ψ x.2 x.1).card * K := by
  simp only [card_filter, Fintype.sum_prod_type] at h ⊢
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [sum_mul]
  exact sum_congr rfl fun ω _ => h ω

section ev
variable {R L M W Msg MsgB Rho Ch Coin Ω0 S Out : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The hint-form game with key u on a list of samples (c, z, y). -/
noncomputable def hintS (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (N : ℕ) (w0 : W) (u : M) (smp : ℕ → Ch × L × M) (H : (M × MsgB) × (W ⊕ Fin N) → Ch)
    (a : SA (M × MsgB) W Ch (R × L × W) MsgB Out) :
    ((Out × ℕ × List MsgB) × (ℕ → W)) × ((M × MsgB) × (W ⊕ Fin N) → Option Ch) :=
  runS (fun μ => (u, μ)) (fun x : Ch × L × M => x.1)
    (fun x => rnd (A x.2.1 - ch x.1 • u + x.2.2))
    (fun x => hintSg A p rt rnd u (ch x.1) x.2.1 x.2.2)
    N w0 smp H a 0 (fun _ => w0) [] (fun _ => none)

/-- The samples of Hint-MLWE on (s, e) with coins γ (cs i) and challenges d i. -/
def hsmp (ch : Ch → R) (s : L) (e : M) (γ : Coin → L × M) (cs : ℕ → Coin) (d : ℕ → Ch) :
    ℕ → Ch × L × M :=
  fun i => (d i, hintOf ch s e γ (cs i) (d i))

section count
variable [Fintype M] [Fintype MsgB] [Fintype W] [Fintype Ch] [Inhabited Ch]

/-- The hint-form game on Hint-MLWE's samples against the one that asks the oracle. -/
theorem hint_pre (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (s : L) (e : M) (γ : Coin → L × M) (N : ℕ) (w0 : W) (cs : ℕ → Coin) (u : M)
    (a : SA (M × MsgB) W Ch (R × L × W) MsgB Out) (hfit : a.fits N)
    (P : ((M × MsgB) × (W ⊕ Fin N) → Ch) → (Out × ℕ × List MsgB) × (ℕ → W) → Prop) :
    (univ.filter fun y : ((M × MsgB) × (W ⊕ Fin N) → Ch) × (Fin N → Ch) =>
        P (ovr y.1 (hintS ch A p rt rnd N w0 u (hsmp ch s e γ cs (strm y.2)) y.1 a).2)
          (hintS ch A p rt rnd N w0 u (hsmp ch s e γ cs (strm y.2)) y.1 a).1).card
      = (univ.filter fun H : (M × MsgB) × (W ⊕ Fin N) → Ch =>
          P H (hintRun ch A p rt rnd s e γ N w0 cs u H a)).card * Fintype.card Ch ^ N := by
  have h := runS_count (fun μ : MsgB => (u, μ))
    (fun c x => rnd (A (hintOf ch s e γ c x).1 - ch x • u + (hintOf ch s e γ c x).2))
    (fun c x => hintSg A p rt rnd u (ch x) (hintOf ch s e γ c x).1 (hintOf ch s e γ c x).2)
    N w0 cs a N 0 (fun _ => w0) [] (fun _ => none) (by omega) hfit (fun _ _ _ => rfl) P
  have e1 : ∀ y : ((M × MsgB) × (W ⊕ Fin N) → Ch) × (Fin N → Ch),
      hintS ch A p rt rnd N w0 u (hsmp ch s e γ cs (strm y.2)) y.1 a
        = runS (fun μ : MsgB => (u, μ)) (fun x : Coin × Ch => x.2)
          (fun x => rnd (A (hintOf ch s e γ x.1 x.2).1 - ch x.2 • u
            + (hintOf ch s e γ x.1 x.2).2))
          (fun x => hintSg A p rt rnd u (ch x.2) (hintOf ch s e γ x.1 x.2).1
            (hintOf ch s e γ x.1 x.2).2)
          N w0 (fun i => (cs i, strm y.2 i)) y.1 a 0 (fun _ => w0) [] (fun _ => none) :=
    fun y => (runS_map (fun x : Coin × Ch => (x.2, hintOf ch s e γ x.1 x.2))
      (fun μ : MsgB => (u, μ)) (fun x : Ch × L × M => x.1)
      (fun x => rnd (A x.2.1 - ch x.1 • u + x.2.2))
      (fun x => hintSg A p rt rnd u (ch x.1) x.2.1 x.2.2) N w0
      (fun i => (cs i, strm y.2 i)) y.1 a 0 (fun _ => w0) [] (fun _ => none)).symm
  refine Eq.trans (congrArg card (Finset.ext fun y => ?_))
    (Eq.trans h (congrArg (· * _) (congrArg card (Finset.ext fun H => ?_))))
  · simp only [mem_filter, mem_univ, true_and]
    rw [e1 y]
  · simp only [mem_filter, mem_univ, true_and]
    rfl

end count

/-- `gameEv` with the challenges of the signatures given: a function of key, Hint-MLWE's
samples on (sk, e0), the tweaks and the adversary's randomness. -/
def gameEvS [Inhabited Ch] (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho)
    (g : S → Rho) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M)
    (γ : Coin → L × M) (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (key : M)
    (y : (((M × MsgB) × (W ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))
      × (Fin ns → Ch)) : Prop :=
  hintEv ch A p rt rnd up Nm Br enc key (pkU A (s' y.1.2.1.1) (e' y.1.2.1.1) key)
    (s' y.1.2.1.1) ns
    (ovr y.1.1 (hintS ch A p rt rnd ns w0 key
      (hsmp ch (sk y.1.2.1.1) (e0 y.1.2.1.1) γ (str c0 ns y.1.2.2) (strm y.2)) y.1.1
      (toSA A p rt rnd enc key ρ0 (pkU A (s' y.1.2.1.1) (e' y.1.2.1.1) key) (s' y.1.2.1.1)
        step ok (str ρ0 n (g ∘ y.1.2.1.2)) (a key) [] [])).2)
    (hintS ch A p rt rnd ns w0 key
      (hsmp ch (sk y.1.2.1.1) (e0 y.1.2.1.1) γ (str c0 ns y.1.2.2) (strm y.2)) y.1.1
      (toSA A p rt rnd enc key ρ0 (pkU A (s' y.1.2.1.1) (e' y.1.2.1.1) key) (s' y.1.2.1.1)
        step ok (str ρ0 n (g ∘ y.1.2.1.2)) (a key) [] [])).1

section prob
variable [Fintype Ω0] [Fintype S] [Fintype Coin] [Fintype Ch] [Fintype M] [Fintype MsgB]
  [Fintype W] [Inhabited Ch] {Ωx : Type} [Fintype Ωx]

theorem gameEv_pre_count (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho)
    (g : S → Rho) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M)
    (γ : Coin → L × M) (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W)))
    (hs : ∀ key, (a key).signs ns) (key : Ωx → M)
    (π : Ωx → (Ω0 × (Fin n → S)) × (Fin ns → Coin)) :
    (univ.filter fun y : (((M × MsgB) × (W ⊕ Fin ns) → Ch) × Ωx) × (Fin ns → Ch) =>
        gameEvS ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (key y.1.2) ((y.1.1, π y.1.2), y.2)).card
      = (univ.filter fun x : ((M × MsgB) × (W ⊕ Fin ns) → Ch) × Ωx =>
          gameEv ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (key x.2) (x.1, π x.2)).card * Fintype.card Ch ^ ns := by
  have h := card_fiber_prod
    (fun (ω : Ωx) (H : (M × MsgB) × (W ⊕ Fin ns) → Ch) (d : Fin ns → Ch) =>
      gameEvS ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (key ω) ((H, π ω), d))
    (fun ω H => gameEv ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (key ω) (H, π ω))
    (Fintype.card Ch ^ ns)
    (fun ω => hint_pre ch A p rt rnd (sk (π ω).1.1) (e0 (π ω).1.1) γ ns w0
      (str c0 ns (π ω).2) (key ω)
      (toSA A p rt rnd enc (key ω) ρ0 (pkU A (s' (π ω).1.1) (e' (π ω).1.1) (key ω))
        (s' (π ω).1.1) step ok (str ρ0 n (g ∘ (π ω).1.2)) (a (key ω)) [] [])
      (toSA_fits _ _ _ _ _ _ _ _ _ _ _ _ _ ns [] [] (hs (key ω)))
      (fun H r => hintEv ch A p rt rnd up Nm Br enc (key ω)
        (pkU A (s' (π ω).1.1) (e' (π ω).1.1) (key ω)) (s' (π ω).1.1) ns H r))
  convert h

/-- The Hint-MLWE event has the same probability with the challenges given, for a key and
game randomness that are functions of one sample. -/
theorem gameEv_pre (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho)
    (g : S → Rho) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M)
    (γ : Coin → L × M) (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W)))
    (hs : ∀ key, (a key).signs ns) (key : Ωx → M)
    (π : Ωx → (Ω0 × (Fin n → S)) × (Fin ns → Coin)) :
    ((univ.filter fun y : (((M × MsgB) × (W ⊕ Fin ns) → Ch) × Ωx) × (Fin ns → Ch) =>
        gameEvS ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (key y.1.2) ((y.1.1, π y.1.2), y.2)).card : ℝ)
        / Fintype.card ((((M × MsgB) × (W ⊕ Fin ns) → Ch) × Ωx) × (Fin ns → Ch))
      = ((univ.filter fun x : ((M × MsgB) × (W ⊕ Fin ns) → Ch) × Ωx =>
          gameEv ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (key x.2) (x.1, π x.2)).card : ℝ)
        / Fintype.card (((M × MsgB) × (W ⊕ Fin ns) → Ch) × Ωx) := by
  rw [gameEv_pre_count ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a hs key π]
  have hc : (0 : ℝ) < (Fintype.card Ch : ℝ) ^ ns :=
    pow_pos (by exact_mod_cast Fintype.card_pos) _
  rw [Fintype.card_prod (((M × MsgB) × (W ⊕ Fin ns) → Ch) × Ωx) (Fin ns → Ch)]
  have hd : Fintype.card (Fin ns → Ch) = Fintype.card Ch ^ ns := by simp
  rw [hd]
  push_cast
  exact mul_div_mul_right _ _ (ne_of_gt hc)

end prob

end ev

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

open Polynomial in
/-- `hd_le_msis` with the Hint-MLWE term as the difference of one function of
(key, samples (c_i, c_i·sk + r_i, c_i·e0 + e₂_i) with uniform c_i, tweaks, adversary's
randomness) between key = A·sk + e0 and a uniform key. -/
theorem hd_le_hmlwe (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (s' : Ω0 → Rho → MV q (Fin ℓ × Fin N)) (e' : Ω0 → Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (a : MV q (Fin k × Fin N) → Adv (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg
      (Msg × Rho × ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N))))
    (hpk0 : ∀ ω, pkU A (s' ω) (e' ω) (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A (s' ω) (e' ω) (t ω) (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (h0 : ∀ ω, ‖s' ω ρ0‖ ≤ bs ∧ ‖e' ω ρ0‖ ≤ be)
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
            (pkU A (s' p.2.1.1) (e' p.2.1.1) (t p.2.1.1) o.1.2.1) (enc o.1.1 none) o.1.2.2)
          (runReal (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A (s' p.2.1.1) (e' p.2.1.1) (t p.2.1.1))
            (s' p.2.1.1) step ok
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 (a (t p.2.1.1)) [] 0 [])) : ℝ)
        / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
            ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              forkExt ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (qh + ns + 1) y).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + (countRuns (fun p : (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N) → Ch)
            × ((Ω0 × (Fin ns → Coin)) × (Fin n → S)) =>
          ∃ ρ ∈ (runSim (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
              (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A (s' p.2.1.1) (e' p.2.1.1) (t p.2.1.1))
              (s' p.2.1.1) step ok (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1
              (a (t p.2.1.1)) [] 0 []).2.1,
            bs < ‖s' p.2.1.1 ρ‖ ∨ be < ‖e' p.2.1.1 ρ‖) : ℝ)
          / allRuns (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N)) Ch
              ((Ω0 × (Fin ns → Coin)) × (Fin n → S))
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  have h := hd_le_msis (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk s' e' step ok γ c0 n ns qh m mc x0 a hpk0 hm hmc h0 hfit hq hs e0 ht w0 hinj
  have e1 : ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
      = ((Finset.univ.filter fun p : ((MV q (Fin k × Fin N) × MsgB)
              × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch)
            × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) =>
          gameEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (t p.2.1.1) p).card : ℝ)
          / allRuns ((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)) Ch
              ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) := by
    have ge1 := gameEv_pre ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a hs
      (fun ω : ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) => t ω.1.1) (fun ω => ω)
    convert ge1
    unfold allRuns
    exact card_inst _ _
  have e2 : ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch))
      = ((Finset.univ.filter fun x : ((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) =>
          gameEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a x.2.1 (x.1, x.2.2)).card : ℝ)
          / Fintype.card (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) := by
    have ge2 := gameEv_pre ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a hs
      (fun ω : MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) => ω.1) (fun ω => ω.2)
    convert ge2
  rw [e1, e2]
  exact h

end final

#print axioms hint_pre
#print axioms gameEv_pre
#print axioms hd_le_hmlwe
