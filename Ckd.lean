/-
Public child derivation in one step from an account key.

A child of the account key t at a path p is t + A s'(ρ) + e'(ρ) with ρ the answer of a key
derivation hash at p. `AdvK` is an adversary that names paths where `Adv` of Game.lean asks for
tweaks, and `runK` is its game with that hash sampled lazily: the first use of a path draws the
next tweak and later uses repeat it. `flat` turns such an adversary into an `Adv` that keeps the
table of paths itself, and `runK_flat` says the two games are the same run. `hd_ckd` is
`hd_final2` for `runK`, with tweaks that are all within the bounds, so the tail term is gone.
`ckd_pub_priv` and `ckd_sign_commit` say the key derived from the public side is the key of the
secret derived from the secret side, and that a signature under that secret passes the hash
check under that key.
-/
import Ext

open Finset Classical

set_option linter.unusedSectionVars false

/-- An adversary against derivation by path: it stops with a message, a path and a signature,
asks the hash, asks for the tweak of a path, or asks for a signature under a path. -/
inductive AdvK (Q C P Rho Sg Msg : Type) : Type
  | done : Msg → P → Sg → AdvK Q C P Rho Sg Msg
  | hash : Q → (C → AdvK Q C P Rho Sg Msg) → AdvK Q C P Rho Sg Msg
  | kdf : P → (Rho → AdvK Q C P Rho Sg Msg) → AdvK Q C P Rho Sg Msg
  | sign : Msg → P → (Option Sg → AdvK Q C P Rho Sg Msg) → AdvK Q C P Rho Sg Msg

section game
variable {Q C P Rho Sg Msg Coin : Type}

/-- The game with the derivation hash sampled lazily. `T` holds the paths used so far. -/
noncomputable def runK (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) :
    AdvK Q C P Rho Sg Msg → (P → Option Rho) → ℕ → ℕ → List Msg →
      (Msg × Rho × Sg) × ℕ × List Msg
  | .done μ p σ, T, n, _, M =>
    match T p with
    | some ρ => ((μ, ρ, σ), n, M)
    | none => ((μ, S.ρs n, σ), n + 1, M)
  | .hash x k, T, n, j, M => runK S G (k (G x)) T n j M
  | .kdf p k, T, n, j, M =>
    match T p with
    | some ρ => runK S G (k ρ) T n j M
    | none => runK S G (k (S.ρs n)) (Function.update T p (some (S.ρs n))) (n + 1) j M
  | .sign μ p k, T, n, j, M =>
    match T p with
    | some ρ => runK S G (k (some (S.signR G ρ μ (S.cs j)))) T n (j + 1) (μ :: M)
    | none => runK S G (k (some (S.signR G (S.ρs n) μ (S.cs j))))
        (Function.update T p (some (S.ρs n))) (n + 1) (j + 1) (μ :: M)

/-- The same adversary for the game of Game.lean: it asks for a tweak at the first use of a
path and keeps the table. -/
noncomputable def flat :
    AdvK Q C P Rho Sg Msg → (P → Option Rho) → Adv Q C Rho Sg Msg (Msg × Rho × Sg)
  | .done μ p σ, T =>
    match T p with
    | some ρ => .done (μ, ρ, σ)
    | none => .rand fun ρ => .done (μ, ρ, σ)
  | .hash x k, T => .hash x fun c => flat (k c) T
  | .kdf p k, T =>
    match T p with
    | some ρ => flat (k ρ) T
    | none => .rand fun ρ => flat (k ρ) (Function.update T p (some ρ))
  | .sign μ p k, T =>
    match T p with
    | some ρ => .sign μ ρ fun o => flat (k o) T
    | none => .rand fun ρ => .sign μ ρ fun o => flat (k o) (Function.update T p (some ρ))

/-- The two games are one run, when the tweaks in the table were issued. -/
theorem runK_flat (S : Sys Q C Rho Sg Msg Coin) (G : Q → C)
    (hiss : ∀ n i, i < n → S.issued n (S.ρs i))
    (a : AdvK Q C P Rho Sg Msg) (T : P → Option Rho) (n j : ℕ) (M : List Msg)
    (hT : ∀ p ρ, T p = some ρ → ∃ i, i < n ∧ S.ρs i = ρ) :
    runReal S G (flat a T) n j M = runK S G a T n j M := by
  have hup : ∀ (T : P → Option Rho) (n : ℕ) (p : P),
      (∀ p ρ, T p = some ρ → ∃ i, i < n ∧ S.ρs i = ρ) →
      ∀ p' ρ, Function.update T p (some (S.ρs n)) p' = some ρ → ∃ i, i < n + 1 ∧ S.ρs i = ρ := by
    intro T n p hT p' ρ h
    by_cases hp : p' = p
    · subst hp
      rw [Function.update_self] at h
      exact ⟨n, Nat.lt_succ_self n, Option.some.inj h⟩
    · rw [Function.update_of_ne hp] at h
      obtain ⟨i, hi, e⟩ := hT p' ρ h
      exact ⟨i, Nat.lt_succ_of_lt hi, e⟩
  induction a generalizing T n j M with
  | done μ p σ =>
    simp only [flat, runK]
    cases T p <;> simp [runReal]
  | hash x k ih =>
    simp only [flat, runK, runReal]
    exact ih _ T n j M hT
  | kdf p k ih =>
    simp only [flat, runK]
    cases h : T p with
    | none =>
      simp only [runReal]
      exact ih _ _ (n + 1) j M (hup T n p hT)
    | some ρ => exact ih _ T n j M hT
  | sign μ p k ih =>
    simp only [flat, runK]
    cases h : T p with
    | none =>
      have hi := hiss (n + 1) n (Nat.lt_succ_self n)
      simp only [runReal, hi, ↓reduceIte]
      exact ih _ _ (n + 1) (j + 1) (μ :: M) (hup T n p hT)
    | some ρ =>
      obtain ⟨i, hi, e⟩ := hT p ρ h
      have hi' : S.issued n ρ := e ▸ hiss n i hi
      simp only [runReal, hi', ↓reduceIte]
      exact ih _ T n (j + 1) (μ :: M) hT

/-- At most m steps that name a path, on any branch. -/
def AdvK.paths : AdvK Q C P Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hash _ k, m => ∀ c, (k c).paths m
  | .kdf _ _, 0 => False
  | .kdf _ k, m + 1 => ∀ ρ, (k ρ).paths m
  | .sign _ _ _, 0 => False
  | .sign _ _ k, m + 1 => ∀ o, (k o).paths m

/-- At most q hash queries on any branch. -/
def AdvK.asks : AdvK Q C P Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hash _ _, 0 => False
  | .hash _ k, q + 1 => ∀ c, (k c).asks q
  | .kdf _ k, q => ∀ ρ, (k ρ).asks q
  | .sign _ _ k, q => ∀ o, (k o).asks q

/-- At most m signatures on any branch. -/
def AdvK.signs : AdvK Q C P Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hash _ k, m => ∀ c, (k c).signs m
  | .kdf _ k, m => ∀ ρ, (k ρ).signs m
  | .sign _ _ _, 0 => False
  | .sign _ _ k, m + 1 => ∀ o, (k o).signs m

theorem Adv.fits_succ {Out : Type} (a : Adv Q C Rho Sg Msg Out) (m : ℕ) (h : a.fits m) :
    a.fits (m + 1) := by
  induction a generalizing m with
  | done o => trivial
  | hash x k ih => exact fun c => ih c m (h c)
  | rand k ih =>
    cases m with
    | zero => exact absurd h (by simp [Adv.fits])
    | succ m => exact fun ρ => ih ρ m (h ρ)
  | sign μ ρ k ih => exact fun o => ih o m (h o)

/-- One tweak for each step that names a path, and one for the path of the output. -/
theorem flat_fits (a : AdvK Q C P Rho Sg Msg) (T : P → Option Rho) (m : ℕ) (h : a.paths m) :
    (flat a T).fits (m + 1) := by
  induction a generalizing T m with
  | done μ p σ =>
    simp only [flat]
    cases T p <;> simp [Adv.fits]
  | hash x k ih =>
    simp only [flat]
    exact fun c => ih c T m (h c)
  | kdf p k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvK.paths])
    | succ m =>
      simp only [flat]
      cases T p with
      | none => exact fun ρ => ih ρ _ m (h ρ)
      | some ρ => exact Adv.fits_succ _ _ (ih ρ T m (h ρ))
  | sign μ p k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvK.paths])
    | succ m =>
      simp only [flat]
      cases T p with
      | none => exact fun ρ o => ih o _ m (h o)
      | some ρ => exact fun o => Adv.fits_succ _ _ (ih o T m (h o))

theorem flat_asks (a : AdvK Q C P Rho Sg Msg) (T : P → Option Rho) (q : ℕ) (h : a.asks q) :
    (flat a T).asks q := by
  induction a generalizing T q with
  | done μ p σ =>
    simp only [flat]
    cases T p <;> simp [Adv.asks]
  | hash x k ih =>
    cases q with
    | zero => exact absurd h (by simp [AdvK.asks])
    | succ q =>
      simp only [flat]
      exact fun c => ih c T q (h c)
  | kdf p k ih =>
    simp only [flat]
    cases T p with
    | none => exact fun ρ => ih ρ _ q (h ρ)
    | some ρ => exact ih ρ T q (h ρ)
  | sign μ p k ih =>
    simp only [flat]
    cases T p with
    | none => exact fun ρ o => ih o _ q (h o)
    | some ρ => exact fun o => ih o T q (h o)

theorem flat_signs (a : AdvK Q C P Rho Sg Msg) (T : P → Option Rho) (m : ℕ) (h : a.signs m) :
    (flat a T).signs m := by
  induction a generalizing T m with
  | done μ p σ =>
    simp only [flat]
    cases T p <;> simp [Adv.signs]
  | hash x k ih =>
    simp only [flat]
    exact fun c => ih c T m (h c)
  | kdf p k ih =>
    simp only [flat]
    cases T p with
    | none => exact fun ρ => ih ρ _ m (h ρ)
    | some ρ => exact ih ρ T m (h ρ)
  | sign μ p k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvK.signs])
    | succ m =>
      simp only [flat]
      cases T p with
      | none => exact fun ρ o => ih o _ m (h o)
      | some ρ => exact fun o => ih o T m (h o)

end game

section keys
variable {R L M W Msg Rho : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The child key computed from the account's public key is the key of the child secret. -/
theorem ckd_pub_priv (A : L →ₗ[R] M) (sP : Rho → L) (eP : Rho → M) (s : L) (e : M) (ρ : Rho) :
    pkU A sP eP (A s + e) ρ = A (s + sP ρ) + (e + eP ρ) := by
  simp only [pkU, map_add]
  abel

/-- A signature made with the child secret passes the hash check under the child key. -/
theorem ckd_sign_commit (H : M × Msg × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (sP : Rho → L) (eP : Rho → M) (t : M) (s : L) (ρ : Rho) (μ : Msg) (r : L)
    (e₂ : M) :
    (sign H A p rt rnd (pkU A sP eP t ρ) (s + sP ρ) μ r e₂).1
      = H (pkU A sP eP t ρ, μ, commit A p rt rnd (pkU A sP eP t ρ)
          (sign H A p rt rnd (pkU A sP eP t ρ) (s + sP ρ) μ r e₂)) := by
  simp [sign, commit]

end keys

section scheme
variable {R L M W Msg Rho Ch P : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- `runK_flat` for the scheme, from the empty table. -/
theorem runK_scheme (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M) (rnd : M → W)
    (enc : Msg → Rho → Msg) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M) (s' : Rho → L)
    (ρs : ℕ → Rho) (cs : ℕ → L × M) (G : M × Msg × W → Ch)
    (a : AdvK (M × Msg × W) Ch P Rho (R × L × W) Msg) :
    runK (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs) G a (fun _ => none) 0 0 []
      = runReal (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs) G (flat a fun _ => none) 0 0 [] :=
  (runK_flat (schemeSys ch A p rt rnd enc t s ρ0 pk s' ρs cs) G (fun _ i hi => ⟨i, hi, rfl⟩) a _ 0 0 [] (fun _ _ h => by simp at h)).symm

end scheme

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg Rho Ch Ω0 S Coin P : Type} [Fintype Rho] [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype Msg] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

open Polynomial in
/-- `hd_final2` for the game by path, with every tweak within bs and be. The adversary names a
path at most n0 times before its output, so n = n0 + 1 tweaks are drawn at most. -/
theorem hd_ckd (g : S → Rho) (ch : Ch → (ZMod q)[X])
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
    (aK : MV q (Fin k × Fin N) → AdvK (MV q (Fin k × Fin N) × Msg × MV (q / Pw) (Fin k × Fin N))
      Ch P Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (n0 : ℕ) (hn : n = n0 + 1)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω v, (Finset.univ.filter fun y : S => pkU A sP eP (t ω) (g y) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hfit : ∀ key, (aK key).paths n0) (hq : ∀ key, (aK key).asks qh)
    (hs : ∀ key, (aK key).signs ns)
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
          (runK (schemeSys ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP (str ρ0 n (g ∘ p.2.2))
            (fun i => γ (str c0 ns p.2.1.2 i))) p.1 (aK (t p.2.1.1)) (fun _ => none) 0 0 [])) : ℝ)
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
              y.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flat (aK key) fun _ => none) (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × Msg) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flat (aK key) fun _ => none) (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × Msg) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × Msg) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * bs + τ * be
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flat (aK key) fun _ => none) y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × Msg) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + (((qh * m * n : ℕ) : ℝ) + 2 * (((n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  subst hn
  have h := hd_final2 (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP γ c0 (n0 + 1) ns qh m mc (fun key => flat (aK key) fun _ => none) hpk0 hm hmc (fun key => flat_fits _ _ _ (hfit key)) (fun key => flat_asks _ _ _ (hq key)) (fun key => flat_signs _ _ _ (hs key)) e0 ht w0 hinj
  have h0 : (Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro y _ hy
    rcases hy with hy | hy
    · exact absurd hy (not_lt.mpr (hgood y).1)
    · exact absurd hy (not_lt.mpr (hgood y).2)
  have hz : ((n0 + 1 : ℕ) : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
      / Fintype.card S = 0 := by
    rw [h0]; simp
  simp only [runK_scheme]
  linarith [h, hz]

end final

#print axioms runK_flat
#print axioms ckd_pub_priv
#print axioms ckd_sign_commit
#print axioms hd_ckd
