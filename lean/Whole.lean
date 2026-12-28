/-
The chain as probabilities, with the Hint-MLWE step as a named term.

`gameEv key` is `hintEv` in the hint-form game with public key `key`: the derived keys are
key + A s'_ρ + e'_ρ, the adversary is given `key`, and signatures come from the hint oracle
on (sk, e0). At key = t = A sk + e0 it is the event of `hd_le_hint`.
`hd_le_hint_prob` is `hd_le_hint` divided out:
  Pr[hd game won] ≤ Pr[gameEv t] + (ns + q_h + 1)·ns·mc/|Coin| + q_h·ns·mc/|Coin|
      + Pr[an issued tweak is large] + (q_h + 2(n+1))·m·n/|S|
-/
import Uni

open Polynomial Classical

theorem frac_arith (L T1 T2 U HINT K2 K3 BIG a5 b5 S Sn c CN HF nn ns' : ℕ) (hS : 0 < S)
    (hc : 0 < c) (hT1 : 0 < T1) (hHF : 0 < HF) (hCN : CN = c ^ ns') (hSn : Sn = S ^ nn)
    (hU : T2 = U * CN) (hT : T2 = T1 * HF)
    (h : L * (S * Sn) * (HF * (c * CN))
      ≤ HINT * (c * CN) * (S * Sn) + K2 * c ^ ns' * U * CN * (S * Sn)
        + K3 * c ^ ns' * T2 * (S * Sn) + BIG * (S * Sn) * (HF * (c * CN))
        + (a5 * S ^ nn + 2 * (b5 * S ^ nn)) * T1 * (HF * (c * CN))) :
    (L : ℝ) / T1 ≤ HINT / T2 + K2 / c + K3 / c + BIG / T1 + (a5 + 2 * b5) / S := by
  rw [← hCN, ← hSn] at h
  have hCNp : 0 < CN := by rw [hCN]; exact pow_pos hc _
  have hSnp : 0 < Sn := by rw [hSn]; exact pow_pos hS _
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hT1r : (0 : ℝ) < T1 := by exact_mod_cast hT1
  have hHFr : (0 : ℝ) < HF := by exact_mod_cast hHF
  have hCNr : (0 : ℝ) < CN := by exact_mod_cast hCNp
  have hSnr : (0 : ℝ) < Sn := by exact_mod_cast hSnp
  have hT2r : (T2 : ℝ) = T1 * HF := by exact_mod_cast hT
  have hUr : (U : ℝ) * CN = T1 * HF := by rw [← hT2r]; exact_mod_cast hU.symm
  have hr : (L : ℝ) * (S * Sn) * (HF * (c * CN))
      ≤ HINT * (c * CN) * (S * Sn) + K2 * CN * U * CN * (S * Sn)
        + K3 * CN * T2 * (S * Sn) + BIG * (S * Sn) * (HF * (c * CN))
        + (a5 * Sn + 2 * (b5 * Sn)) * T1 * (HF * (c * CN)) := by exact_mod_cast h
  have e2 : (K2 : ℝ) * CN * U * CN * (S * Sn) = K2 * CN * (T1 * HF) * (S * Sn) := by
    rw [← hUr]; ring
  rw [e2, hT2r] at hr
  rw [hT2r, ← sub_nonneg]
  have key : (HINT : ℝ) / (T1 * HF) + K2 / c + K3 / c + BIG / T1 + (a5 + 2 * b5) / S - L / T1
      = (HINT * (c * CN) * (S * Sn) + K2 * CN * (T1 * HF) * (S * Sn)
          + K3 * CN * (T1 * HF) * (S * Sn) + BIG * (S * Sn) * (HF * (c * CN))
          + (a5 * Sn + 2 * (b5 * Sn)) * T1 * (HF * (c * CN))
          - L * (S * Sn) * (HF * (c * CN))) / (T1 * HF * c * CN * S * Sn) := by
    field_simp
  rw [key]
  exact div_nonneg (sub_nonneg.mpr hr) (by positivity)

theorem card_split {Vv Ms Ww C Ωa Ωb : Type} [Fintype Vv] [Fintype Ms] [Fintype Ww] [Fintype C]
    [Fintype Ωa] [Fintype Ωb] (n : ℕ) (h : Fintype.card Ωb = Fintype.card Ωa) :
    allRuns ((Vv × Ms) × (Ww ⊕ Fin n)) C Ωb
      = allRuns (Vv × Ms × Ww) C Ωa * Fintype.card ((Vv × Ms) × Fin n → C) := by
  unfold allRuns
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, h]
  have e : Fintype.card Vv * Fintype.card Ms * (Fintype.card Ww + n)
      = Fintype.card Vv * (Fintype.card Ms * Fintype.card Ww)
        + Fintype.card Vv * Fintype.card Ms * n := by ring
  rw [e, pow_add]
  ring

/-- A count over the oracle against a count over Q answers, as fractions. -/
theorem acc_prob {Qx C Ω : Type} [Fintype Qx] [Fintype C] [Fintype Ω] [Nonempty C]
    [Nonempty Ω] (X Wn Q : ℕ)
    (h : X * Fintype.card C ^ Q ≤ Wn * Fintype.card C ^ Fintype.card Qx) :
    (X : ℝ) / Fintype.card ((Qx → C) × Ω) ≤ (Wn : ℝ) / Fintype.card (Ω × (Fin Q → C)) := by
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hr : (X : ℝ) * (Fintype.card C : ℝ) ^ Q
      ≤ Wn * (Fintype.card C : ℝ) ^ Fintype.card Qx := by exact_mod_cast h
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hr hΩ.le]

section ev
variable {R L M W Msg MsgB Rho Ch Coin Ω0 S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The derived keys of a public key. -/
def pkU (A : L →ₗ[R] M) (s' : Rho → L) (e' : Rho → M) (key : M) : Rho → M :=
  fun ρ => key + A (s' ρ) + e' ρ

/-- `hintEv` in the hint-form game with public key `key`. -/
def gameEv (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (key : M)
    (x : ((M × MsgB) × (W ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) : Prop :=
  hintEv ch A p rt rnd up Nm Br enc key (pkU A (s' x.2.1.1) (e' x.2.1.1) key) (s' x.2.1.1) ns x.1
    (hintGame ch A p rt rnd (hintOf ch (sk x.2.1.1) (e0 x.2.1.1) γ) ns w0 (str c0 ns x.2.2) key
      x.1 (toSA A p rt rnd enc key ρ0 (pkU A (s' x.2.1.1) (e' x.2.1.1) key) (s' x.2.1.1)
        step ok (str ρ0 n (g ∘ x.2.1.2)) (a key) [] []))

/-- The hint-form game with a uniform key ω.1, as the hash-only algorithm `bH`. -/
noncomputable def uniB (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) :
    M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) → HA (((M × MsgB) × (W ⊕ Fin ns)) × W) Ch
      (((((Msg × Rho × (R × L × W)) × List Rho × List (Msg × Rho)) × ℕ × List MsgB) × (ℕ → W)) ×
        Ch) :=
  bHΩ (fun ω μ => (ω.1, μ))
    (fun ω c x => rnd (A (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).1 - ch x • ω.1
      + (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).2))
    (fun ω c x => hintSg A p rt rnd ω.1 (ch x) (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).1
      (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).2)
    ns w0 (fun ω => str c0 ns ω.2.2) (fun ω => fkT enc ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1))
    (fun ω => fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1))
    (fun ω => toSA A p rt rnd enc ω.1 ρ0 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1)
      step ok (str ρ0 n (g ∘ ω.2.1.2)) (a ω.1) [] [])

/-- The extractor succeeds: the run wins at a query and, with that answer redrawn, the
difference of the two outputs is an MSIS solution for [A | I | −key] of norm 2·Br. -/
def forkExt (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) [Inhabited Ch]
    (Qn : ℕ) (y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin Qn → Ch)) × Ch) : Prop :=
  ∃ i : Fin Qn,
    winsG (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (ptH ns (fkT enc ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1)) (fwT A p rt rnd (pkU A (s'
          ω.2.1.1) (e' ω.2.1.1) ω.1)) oc.1,
          fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1))
      (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc => (fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1,
        fzT A p rt rnd up ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1) oc.1))
      (uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a) (fun ω => ω.1) ch A up Nm Br i y.1
    ∧ forkSolG (fun (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) oc =>
        (fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) oc.1,
          fzT A p rt rnd up ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1) oc.1))
      (uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a) (fun ω => ω.1) ch A Nm Br i y.1
      (y.1.1, Function.update y.1.2 i y.2)

section fork
variable [Fintype Ω0] [Fintype S] [Fintype Coin] [Fintype Ch] [Fintype M] [Fintype MsgB]
  [Fintype W] [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

/-- With a uniform key: Pr[gameEv] ≤ Q/|C| + √(Q·Pr[forkExt]), Q = q_h + ns + 1. -/
theorem game_fork (ch : Ch → R) (hch : Function.Injective ch) (A : L →ₗ[R] M) (p : R)
    (rt : M → M) (rnd : M → W) (up : W → M)
    (Nm : AddGroupSeminorm (L × M)) (Br : ℝ) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin → L × M)
    (c0 : Coin) (n ns qh : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W)))
    (hq : ∀ key, (a key).asks qh) (hs : ∀ key, (a key).signs ns) :
    ((Finset.univ.filter fun x : ((M × MsgB) × (W ⊕ Fin ns) → Ch) × (M × ((Ω0 × (Fin n → S)) × (Fin
      ns → Coin))) =>
        gameEv ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a x.2.1
          (x.1, x.2.2)).card : ℝ)
        / Fintype.card (((M × MsgB) × (W ⊕ Fin ns) → Ch) × (M × ((Ω0 × (Fin n → S)) × (Fin ns →
          Coin))))
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (((Finset.univ.filter fun y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              forkExt ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (qh + ns + 1)
                y).card : ℝ)
            / (Fintype.card ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch))) := by
  have : Nonempty Coin := ⟨c0⟩
  have : Nonempty M := ⟨0⟩
  have h := hint_acc (Ω := M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) ch A p rt rnd up Nm Br enc (fun ω => ω.1) ρ0
    (fun ω => pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (fun ω => s' ω.2.1.1) step ok
    (fun ω => str ρ0 n (g ∘ ω.2.1.2))
    (fun ω c x => rnd (A (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).1 - ch x • ω.1
      + (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).2))
    (fun ω c x => hintSg A p rt rnd ω.1 (ch x) (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).1
      (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).2)
    ns w0 (fun ω => str c0 ns ω.2.2) (fun ω => a ω.1) qh (fun ω => hq _) (fun ω => hs _)
  have h1 := acc_prob (Qx := (M × MsgB) × (W ⊕ Fin ns)) (C := Ch) (Ω := M × ((Ω0 × (Fin n → S)) ×
    (Fin ns → Coin))) _ _
    (qh + ns + 1) h
  have hf := runH_fork (Ω := M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) (fun ω (μ : MsgB) => (ω.1,
    μ))
    (fun ω c x => rnd (A (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).1 - ch x • ω.1
      + (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).2))
    (fun ω c x => hintSg A p rt rnd ω.1 (ch x) (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).1
      (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).2)
    ns w0 (fun ω => str c0 ns ω.2.2) (fun ω => fkT enc ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1))
    (fun ω => fwT A p rt rnd (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1))
    (fun ω => toSA A p rt rnd enc ω.1 ρ0 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1)
      step ok (str ρ0 n (g ∘ ω.2.1.2)) (a ω.1) [] [])
    qh (fun ω => ω.1) ch hch A up Nm Br
    (fun ω => fzT A p rt rnd up ω.1 (pkU A (s' ω.2.1.1) (e' ω.2.1.1) ω.1) (s' ω.2.1.1))
  have h2 := le_trans h1 (by convert hf)
  convert h2
  · exact Iff.rfl
  · exact Iff.rfl

end fork

end ev

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

theorem hd_le_hint_prob (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (w0 : MV (q / Pw) (Fin k × Fin N)) :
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
      ≤ ((Finset.univ.filter fun p : ((MV q (Fin k × Fin N) × MsgB)
              × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch)
            × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) =>
          gameEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (t p.2.1.1) p).card : ℝ)
          / allRuns ((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)) Ch
              ((Ω0 × (Fin n → S)) × (Fin ns → Coin))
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
  have : Nonempty Coin := ⟨c0⟩
  have h := hd_le_hint (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk
    (fun ω => pkU A (s' ω) (e' ω) (t ω)) s' e' step ok γ c0 n ns qh m mc x0 (fun ω => a (t ω)) hpk0 hm hmc
    (fun _ _ => rfl) h0 (fun ω => hfit _) (fun ω => hq _) (fun ω => hs _) e0 ht w0
  have h2 := frac_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n ns Fintype.card_pos Fintype.card_pos
    (by unfold allRuns; refine @Fintype.card_pos _ ?_ ?_; infer_instance) Fintype.card_pos
    (by simp) (by simp)
    (by unfold allRuns
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
        ring)
    (by unfold allRuns
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
        ring) h
  convert h2
  exact Iff.rfl

/-- The hd game to MSIS. With Q = q_h + ns + 1:
  Pr[hd game won] ≤ Q/|C| + √(Q·Pr[forkExt]) + (Pr[gameEv at t] − Pr[gameEv at a uniform key])
      + (ns + q_h + 1)·ns·mc/|Coin| + q_h·ns·mc/|Coin| + Pr[a handle the reduction issued is large]
      + 3·(q_h + n + 1)·m·n/|S|
The difference is the advantage of the Hint-MLWE distinguisher that runs the reduction and
the adversary with the hint oracle and outputs `gameEv`. -/
theorem hd_le_msis (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
        + (((Finset.univ.filter fun p : ((MV q (Fin k × Fin N) × MsgB)
              × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch)
            × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)) =>
          gameEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (t p.2.1.1) p).card : ℝ)
          / allRuns ((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns)) Ch
              ((Ω0 × (Fin n → S)) × (Fin ns → Coin))
          - ((Finset.univ.filter fun x : ((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) =>
          gameEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a x.2.1 (x.1, x.2.2)).card : ℝ)
          / Fintype.card (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))))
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
  have h1 := hd_le_hint_prob (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0
    t sk s' e' step ok γ c0 n ns qh m mc x0 a hpk0 hm hmc h0 hfit hq hs e0 ht w0
  have h2 := game_fork ch hinj A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
    (pairSemi (q' := q) (1 : ℝ) zero_le_one)
    (B + τ * bs + τ * be
      + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
    enc ρ0 g step ok sk e0 s' e' γ c0 n ns qh w0 a hq hs
  have h3 : ((Finset.univ.filter fun x : ((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) =>
          gameEv ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a x.2.1 (x.1, x.2.2)).card : ℝ)
          / Fintype.card (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))))
      ≤ ((qh + ns + 1 : ℕ) : ℝ) / Fintype.card Ch
        + Real.sqrt (((qh + ns + 1 : ℕ) : ℝ)
          * (((Finset.univ.filter fun y : ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) × Ch =>
              forkExt ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step ok sk e0 s' e' γ c0 n ns w0 a (qh + ns + 1) y).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch))) := by
    convert h2
  linarith

end final

#print axioms hd_le_hint_prob
#print axioms game_fork
#print axioms hd_le_msis
