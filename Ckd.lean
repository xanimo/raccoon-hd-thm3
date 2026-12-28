/-
Public child derivation along a chain from an account key.

A path is a list of indices with the last step first. The child at i :: p is the handle at p
with a fresh tweak added, the fresh tweak being the answer of a key derivation hash at the
path, and the handle at the empty path is the account. `AdvK` is an adversary that names paths
where `Adv` of Game.lean names parent handles, and `runK` is its game with that hash sampled
lazily: the first derivation of a path draws the next tweak and later ones repeat the handle.
A path is derived only after its parent, and only from a parent of level below D. `flat` turns
such an adversary into an `Adv` that keeps the table of paths itself, and `runK_flat` says the
two games are the same run. `hd_ckd` is `hd_final2` for `runK`, with fresh tweaks that are all
within the bounds, so the tail term is gone and a handle's tweak is within D times the bounds.
A signature and a forgery are under the empty path or a path the adversary derived. `ckd_pub_priv` and `ckd_sign_commit` say
the key derived from the public side is the key of the secret derived from the secret side,
and that a signature under that secret passes the hash check under that key.
-/
import Ext

open Finset Classical

set_option linter.unusedSectionVars false

/-- An adversary against derivation by path: it stops with a message, a path and a signature,
asks the hash, asks for the handle of a path, or asks for a signature under a path. -/
inductive AdvK (Q C ι Rho Sg Msg : Type) : Type
  | done : Msg → List ι → Sg → AdvK Q C ι Rho Sg Msg
  | hash : Q → (C → AdvK Q C ι Rho Sg Msg) → AdvK Q C ι Rho Sg Msg
  | kdf : List ι → (Option Rho → AdvK Q C ι Rho Sg Msg) → AdvK Q C ι Rho Sg Msg
  | sign : Msg → List ι → (Option Sg → AdvK Q C ι Rho Sg Msg) → AdvK Q C ι Rho Sg Msg

section game
variable {Q C ι Rho Sg Msg MsgB Coin : Type}

/-- The handle of a path's parent: the account for a path of one step, the table's otherwise. -/
def parentOf (ρ0 : Rho) (T : List ι → Option Rho) : List ι → Option Rho
  | [] => none
  | [_] => some ρ0
  | _ :: j :: q => T (j :: q)

/-- The handle a path signs with: the account's for the empty path, the table's otherwise. -/
def signerOf (ρ0 : Rho) (T : List ι → Option Rho) : List ι → Option Rho
  | [] => some ρ0
  | i :: p => T (i :: p)

/-- A handle may have children when it is the account or was issued, and its level is below
D. -/
def okD (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (I : List Rho) (par : Rho) : Prop :=
  (par = ρ0 ∨ par ∈ I) ∧ lvl par < D

/-- The game with the derivation hash sampled lazily. `T` holds the paths derived so far and
`I` their handles. -/
noncomputable def runK (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (lvl : Rho → ℕ) (D : ℕ)
    (ρ0 : Rho) :
    AdvK Q C ι Rho Sg Msg → (List ι → Option Rho) → List Rho → ℕ → List (Msg × Rho) →
      (Msg × Rho × Sg) × List Rho × List (Msg × Rho)
  | .done μ p σ, T, I, _, M => ((μ, (T p).getD ρ0, σ), I, M)
  | .hash x k, T, I, j, M => runK S G lvl D ρ0 (k (G x)) T I j M
  | .kdf p k, T, I, j, M =>
    match T p with
    | some ρ => runK S G lvl D ρ0 (k (some ρ)) T I j M
    | none =>
      match parentOf ρ0 T p with
      | some ρp =>
        if lvl ρp < D then
          runK S G lvl D ρ0 (k (some (S.child I ρp)))
            (Function.update T p (some (S.child I ρp))) (S.child I ρp :: I) j M
        else runK S G lvl D ρ0 (k none) T I j M
      | none => runK S G lvl D ρ0 (k none) T I j M
  | .sign μ p k, T, I, j, M =>
    match signerOf ρ0 T p with
    | some ρ => runK S G lvl D ρ0 (k (some (S.signR G ρ μ (S.cs j)))) T I (j + 1) ((μ, ρ) :: M)
    | none => runK S G lvl D ρ0 (k none) T I j M

/-- The same adversary for the game of Game.lean: it names the parent's handle at the first
derivation of a path and keeps the table. -/
noncomputable def flat (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) :
    AdvK Q C ι Rho Sg Msg → (List ι → Option Rho) → Adv Q C Rho Sg Msg (Msg × Rho × Sg)
  | .done μ p σ, T => .done (μ, (T p).getD ρ0, σ)
  | .hash x k, T => .hash x fun c => flat lvl D ρ0 (k c) T
  | .kdf p k, T =>
    match T p with
    | some ρ => flat lvl D ρ0 (k (some ρ)) T
    | none =>
      match parentOf ρ0 T p with
      | some ρp =>
        if lvl ρp < D then
          .rand ρp fun ρ => flat lvl D ρ0 (k (some ρ)) (Function.update T p (some ρ))
        else flat lvl D ρ0 (k none) T
      | none => flat lvl D ρ0 (k none) T
  | .sign μ p k, T =>
    match signerOf ρ0 T p with
    | some ρ => .sign μ ρ fun o => flat lvl D ρ0 (k o) T
    | none => flat lvl D ρ0 (k none) T

theorem parentOf_mem (ρ0 : Rho) (T : List ι → Option Rho) (I : List Rho)
    (hT : ∀ p ρ, T p = some ρ → ρ ∈ I) (p : List ι) (ρp : Rho)
    (h : parentOf ρ0 T p = some ρp) : ρp = ρ0 ∨ ρp ∈ I := by
  match p, h with
  | [_], h => exact Or.inl (Option.some.inj h).symm
  | _ :: j :: q, h => exact Or.inr (hT _ _ h)

theorem signerOf_mem (ρ0 : Rho) (T : List ι → Option Rho) (I : List Rho)
    (hT : ∀ p ρ, T p = some ρ → ρ ∈ I) (p : List ι) (ρ : Rho)
    (h : signerOf ρ0 T p = some ρ) : ρ = ρ0 ∨ ρ ∈ I := by
  match p, h with
  | [], h => exact Or.inl (Option.some.inj h).symm
  | _ :: _, h => exact Or.inr (hT _ _ h)

/-- The two games are one run, when the handles in the table were issued. -/
theorem runK_flat (S : Sys Q C Rho Sg Msg Coin) (G : Q → C) (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho)
    (hroot : S.root = ρ0) (hok : ∀ I par, S.ok I par ↔ okD lvl D ρ0 I par)
    (a : AdvK Q C ι Rho Sg Msg) (T : List ι → Option Rho) (I : List Rho) (j : ℕ) (M : List (Msg ×
      Rho))
    (hT : ∀ p ρ, T p = some ρ → ρ ∈ I) :
    runReal S G (flat lvl D ρ0 a T) I j M = runK S G lvl D ρ0 a T I j M := by
  induction a generalizing T I j M with
  | done μ p σ => rfl
  | hash x k ih =>
    simp only [flat, runK, runReal]
    exact ih _ T I j M hT
  | kdf p k ih =>
    simp only [flat, runK]
    cases h : T p with
    | some ρ => exact ih _ T I j M hT
    | none =>
      cases hp : parentOf ρ0 T p with
      | none => exact ih _ T I j M hT
      | some ρp =>
        by_cases hl : lvl ρp < D
        · have ho : S.ok I ρp := (hok I ρp).mpr ⟨parentOf_mem ρ0 T I hT p ρp hp, hl⟩
          simp only [hl, ↓reduceIte, runReal, ho]
          refine ih _ _ _ j M fun p' ρ hρ => ?_
          by_cases e : p' = p
          · subst e
            rw [Function.update_self] at hρ
            rw [← Option.some.inj hρ]
            exact List.mem_cons_self ..
          · rw [Function.update_of_ne e] at hρ
            exact List.mem_cons_of_mem _ (hT p' ρ hρ)
        · simp only [hl, ↓reduceIte]
          exact ih _ T I j M hT
  | sign μ p k ih =>
    simp only [flat, runK]
    cases h : signerOf ρ0 T p with
    | none => exact ih _ T I j M hT
    | some ρ =>
      have hi : S.may I ρ := by
        rw [Sys.may, hroot]
        exact signerOf_mem ρ0 T I hT p ρ h
      simp only [runReal, hi, ↓reduceIte]
      exact ih _ T I (j + 1) ((μ, ρ) :: M) hT

/-- At most m derivations on any branch. -/
def AdvK.paths : AdvK Q C ι Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hash _ k, m => ∀ c, (k c).paths m
  | .kdf _ _, 0 => False
  | .kdf _ k, m + 1 => ∀ ρ, (k ρ).paths m
  | .sign _ _ k, m => ∀ o, (k o).paths m

/-- At most q hash queries on any branch. -/
def AdvK.asks : AdvK Q C ι Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hash _ _, 0 => False
  | .hash _ k, q + 1 => ∀ c, (k c).asks q
  | .kdf _ k, q => ∀ ρ, (k ρ).asks q
  | .sign _ _ k, q => ∀ o, (k o).asks q

/-- At most m signatures on any branch. -/
def AdvK.signs : AdvK Q C ι Rho Sg Msg → ℕ → Prop
  | .done _ _ _, _ => True
  | .hash _ k, m => ∀ c, (k c).signs m
  | .kdf _ k, m => ∀ ρ, (k ρ).signs m
  | .sign _ _ _, 0 => False
  | .sign _ _ k, m + 1 => ∀ o, (k o).signs m

theorem Adv.signs_succ {Out : Type} (a : Adv Q C Rho Sg Msg Out) (m : ℕ) (h : a.signs m) :
    a.signs (m + 1) := by
  induction a generalizing m with
  | done o => trivial
  | hash x k ih => exact fun c => ih c m (h c)
  | rand par k ih => exact fun ρ => ih ρ m (h ρ)
  | sign μ ρ k ih =>
    cases m with
    | zero => exact absurd h (by simp [Adv.signs])
    | succ m => exact fun o => ih o m (h o)

/-- One tweak for each derivation. -/
theorem flat_fits (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (a : AdvK Q C ι Rho Sg Msg)
    (T : List ι → Option Rho) (m : ℕ) (h : a.paths m) : (flat lvl D ρ0 a T).fits m := by
  induction a generalizing T m with
  | done μ p σ => trivial
  | hash x k ih =>
    simp only [flat]
    exact fun c => ih c T m (h c)
  | kdf p k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvK.paths])
    | succ m =>
      simp only [flat]
      cases T p with
      | some ρ => exact Adv.fits_succ _ _ (ih _ T m (h _))
      | none =>
        cases parentOf ρ0 T p with
        | none => exact Adv.fits_succ _ _ (ih _ T m (h _))
        | some ρp =>
          by_cases hl : lvl ρp < D
          · simp only [hl, ↓reduceIte]
            exact fun ρ => ih _ _ m (h _)
          · simp only [hl, ↓reduceIte]
            exact Adv.fits_succ _ _ (ih _ T m (h _))
  | sign μ p k ih =>
    simp only [flat]
    cases signerOf ρ0 T p with
    | none => exact ih _ T m (h _)
    | some ρ => exact fun o => ih o T m (h o)

theorem flat_asks (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (a : AdvK Q C ι Rho Sg Msg)
    (T : List ι → Option Rho) (q : ℕ) (h : a.asks q) : (flat lvl D ρ0 a T).asks q := by
  induction a generalizing T q with
  | done μ p σ => trivial
  | hash x k ih =>
    cases q with
    | zero => exact absurd h (by simp [AdvK.asks])
    | succ q =>
      simp only [flat]
      exact fun c => ih c T q (h c)
  | kdf p k ih =>
    simp only [flat]
    cases T p with
    | some ρ => exact ih _ T q (h _)
    | none =>
      cases parentOf ρ0 T p with
      | none => exact ih _ T q (h _)
      | some ρp =>
        by_cases hl : lvl ρp < D
        · simp only [hl, ↓reduceIte]
          exact fun ρ => ih _ _ q (h _)
        · simp only [hl, ↓reduceIte]
          exact ih _ T q (h _)
  | sign μ p k ih =>
    simp only [flat]
    cases signerOf ρ0 T p with
    | none => exact ih _ T q (h _)
    | some ρ => exact fun o => ih o T q (h o)

theorem flat_signs (lvl : Rho → ℕ) (D : ℕ) (ρ0 : Rho) (a : AdvK Q C ι Rho Sg Msg)
    (T : List ι → Option Rho) (m : ℕ) (h : a.signs m) : (flat lvl D ρ0 a T).signs m := by
  induction a generalizing T m with
  | done μ p σ => trivial
  | hash x k ih =>
    simp only [flat]
    exact fun c => ih c T m (h c)
  | kdf p k ih =>
    simp only [flat]
    cases T p with
    | some ρ => exact ih _ T m (h _)
    | none =>
      cases parentOf ρ0 T p with
      | none => exact ih _ T m (h _)
      | some ρp =>
        by_cases hl : lvl ρp < D
        · simp only [hl, ↓reduceIte]
          exact fun ρ => ih _ _ m (h _)
        · simp only [hl, ↓reduceIte]
          exact ih _ T m (h _)
  | sign μ p k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvK.signs])
    | succ m =>
      simp only [flat]
      cases signerOf ρ0 T p with
      | none => exact Adv.signs_succ _ _ (ih _ T m (h _))
      | some ρ => exact fun o => ih o T m (h o)

/-- Derive every suffix of p, the shortest first, then go on as a. -/
def deriveK : List ι → AdvK Q C ι Rho Sg Msg → AdvK Q C ι Rho Sg Msg
  | [], a => a
  | i :: p, a => deriveK p (.kdf (i :: p) fun _ => a)

/-- The same adversary, deriving the path of its output before it stops when that path is at
most D steps, so that a forgery under a path it never derived counts. -/
def AdvK.close (D : ℕ) : AdvK Q C ι Rho Sg Msg → AdvK Q C ι Rho Sg Msg
  | .done μ p σ => if p.length ≤ D then deriveK p (.done μ p σ) else .done μ p σ
  | .hash x k => .hash x fun c => (k c).close D
  | .kdf p k => .kdf p fun ρ => (k ρ).close D
  | .sign μ p k => .sign μ p fun o => (k o).close D

theorem AdvK.paths_le (a : AdvK Q C ι Rho Sg Msg) (m m' : ℕ) (h : a.paths m) (hm : m ≤ m') :
    a.paths m' := by
  induction a generalizing m m' with
  | done μ p σ => trivial
  | hash x k ih => exact fun c => ih c m m' (h c) hm
  | kdf p k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvK.paths])
    | succ m =>
      cases m' with
      | zero => omega
      | succ m' => exact fun ρ => ih ρ m m' (h ρ) (by omega)
  | sign μ p k ih => exact fun o => ih o m m' (h o) hm

theorem deriveK_paths (p : List ι) (a : AdvK Q C ι Rho Sg Msg) (m : ℕ) (h : a.paths m) :
    (deriveK p a).paths (m + p.length) := by
  induction p generalizing a m with
  | nil => exact h
  | cons i p ih =>
    have h1 : (AdvK.kdf (i :: p) fun _ => a).paths (m + 1) := fun _ => h
    have h2 := ih _ (m + 1) h1
    have e : m + (i :: p).length = m + 1 + p.length := by simp only [List.length_cons]; omega
    rw [e]
    exact h2

theorem deriveK_asks (p : List ι) (a : AdvK Q C ι Rho Sg Msg) (q : ℕ) (h : a.asks q) :
    (deriveK p a).asks q := by
  induction p generalizing a with
  | nil => exact h
  | cons i p ih => exact ih _ fun _ => h

theorem deriveK_signs (p : List ι) (a : AdvK Q C ι Rho Sg Msg) (m : ℕ) (h : a.signs m) :
    (deriveK p a).signs m := by
  induction p generalizing a with
  | nil => exact h
  | cons i p ih => exact ih _ fun _ => h

theorem AdvK.close_paths (D : ℕ) (a : AdvK Q C ι Rho Sg Msg) (m : ℕ) (h : a.paths m) :
    (a.close D).paths (m + D) := by
  induction a generalizing m with
  | done μ p σ =>
    simp only [AdvK.close]
    by_cases hp : p.length ≤ D
    · simp only [hp, ↓reduceIte]
      exact AdvK.paths_le _ _ _ (deriveK_paths p (.done μ p σ) 0 trivial) (by omega)
    · simp only [hp, ↓reduceIte]
      trivial
  | hash x k ih => exact fun c => ih c m (h c)
  | kdf p k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvK.paths])
    | succ m =>
      have e : m + 1 + D = m + D + 1 := by omega
      rw [e]
      exact fun ρ => ih ρ m (h ρ)
  | sign μ p k ih => exact fun o => ih o m (h o)

theorem AdvK.close_asks (D : ℕ) (a : AdvK Q C ι Rho Sg Msg) (q : ℕ) (h : a.asks q) :
    (a.close D).asks q := by
  induction a generalizing q with
  | done μ p σ =>
    simp only [AdvK.close]
    by_cases hp : p.length ≤ D
    · simp only [hp, ↓reduceIte]
      exact deriveK_asks p _ q trivial
    · simp only [hp, ↓reduceIte]
      trivial
  | hash x k ih =>
    cases q with
    | zero => exact absurd h (by simp [AdvK.asks])
    | succ q => exact fun c => ih c q (h c)
  | kdf p k ih => exact fun ρ => ih ρ q (h ρ)
  | sign μ p k ih => exact fun o => ih o q (h o)

theorem AdvK.close_signs (D : ℕ) (a : AdvK Q C ι Rho Sg Msg) (m : ℕ) (h : a.signs m) :
    (a.close D).signs m := by
  induction a generalizing m with
  | done μ p σ =>
    simp only [AdvK.close]
    by_cases hp : p.length ≤ D
    · simp only [hp, ↓reduceIte]
      exact deriveK_signs p _ m trivial
    · simp only [hp, ↓reduceIte]
      trivial
  | hash x k ih => exact fun c => ih c m (h c)
  | kdf p k ih => exact fun ρ => ih ρ m (h ρ)
  | sign μ p k ih =>
    cases m with
    | zero => exact absurd h (by simp [AdvK.signs])
    | succ m => exact fun o => ih o m (h o)

end game

section keys
variable {R L M W Msg MsgB Rho : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- The child key computed from the account's public key is the key of the child secret. -/
theorem ckd_pub_priv (A : L →ₗ[R] M) (sP : Rho → L) (eP : Rho → M) (s : L) (e : M) (ρ : Rho) :
    pkU A sP eP (A s + e) ρ = A (s + sP ρ) + (e + eP ρ) := by
  simp only [pkU, map_add]
  abel

/-- A signature made with the child secret passes the hash check under the child key. -/
theorem ckd_sign_commit (H : M × MsgB × W → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (sP : Rho → L) (eP : Rho → M) (t : M) (s : L) (ρ : Rho) (μ : MsgB) (r : L)
    (e₂ : M) :
    (sign H A p rt rnd (pkU A sP eP t ρ) (s + sP ρ) μ r e₂).1
      = H (pkU A sP eP t ρ, μ, commit A p rt rnd (pkU A sP eP t ρ)
          (sign H A p rt rnd (pkU A sP eP t ρ) (s + sP ρ) μ r e₂)) := by
  simp [sign, commit]

end keys

section scheme
variable {R L M W Msg MsgB Rho Ch ι S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

/-- `runK_flat` for the scheme, from the empty table. -/
theorem runK_scheme (g : S → Rho) (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Option M → MsgB) (t : M) (s : L) (ρ0 : Rho) (pk : Rho → M)
    (s' : Rho → L) (step : Rho → Rho → Rho) (lvl : Rho → ℕ) (D : ℕ) (cs : ℕ → L × M) (n : ℕ)
    (f : Fin n → S) (G : M × MsgB × W → Ch)
    (a : AdvK (M × MsgB × W) Ch ι Rho (R × L × W) Msg) :
    runK (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n f) G lvl D ρ0 a
        (fun _ => none) [] 0 []
      = runReal (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n f) G
        (flat lvl D ρ0 a fun _ => none) [] 0 [] :=
  (runK_flat (sysS g ch A p rt rnd enc t s ρ0 pk s' step (okD lvl D ρ0) cs n f) G lvl D ρ0
    rfl (fun _ _ => Iff.rfl) a _ [] 0 [] (fun _ _ h => by simp at h)).symm

end scheme

section final
variable {q N k : ℕ} [NeZero q] [NeZero N]
variable {ℓ Pt Pw midt midw τ : ℕ} [NeZero (q / Pt)] [NeZero (q / Pw)]
  {Msg MsgB Rho Ch Ω0 S Coin ι : Type} [Fintype S] [Fintype Ω0] [Fintype Coin]
  [Fintype MsgB] [Fintype Ch]
  [Fintype (MV q (Fin k × Fin N))] [Fintype (MV (q / Pw) (Fin k × Fin N))]
  [Inhabited Ch] [Nonempty Ω0] [Nonempty S]

open Polynomial in
/-- `hd_final2` for the game by path, with every fresh tweak within bs and be. The adversary
derives at most n paths. -/
theorem hd_ckd (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (lvl : Rho → ℕ) (D : ℕ)
    (hbs : 0 ≤ bs) (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP (step a b) = sP a + sP b) (heP : ∀ a b, eP (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0) (he0 : eP ρ0 = 0) (hlvl : ∀ a b, lvl (step a b) = lvl a + 1)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (aK : MV q (Fin k × Fin N) → AdvK (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (hfit : ∀ key, (aK key).paths n) (hq : ∀ key, (aK key).asks qh)
    (hs : ∀ key, (aK key).signs ns)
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
          (runK (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step (okD lvl D ρ0)
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 lvl D ρ0 (aK (t p.2.1.1))
            (fun _ => none) [] 0 [])) : ℝ)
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
              y.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none) (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none) (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flat lvl D ρ0 (aK key) fun _ => none) y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  have h := hd_final2 (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP step (okD lvl D ρ0) lvl D hbs hbe hsP heP hs0 he0 hlvl (fun _ _ ho => ho) γ c0 n ns qh m mc x0 (fun key => flat lvl D ρ0 (aK key) fun _ => none) hpk0 hm hmc (fun key => flat_fits _ _ _ _ _ _ (hfit key)) (fun key => flat_asks _ _ _ _ _ _ (hq key)) (fun key => flat_signs _ _ _ _ _ _ (hs key)) e0 ht w0 hinj
  have h0 : (Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro y _ hy
    rcases hy with hy | hy
    · exact absurd hy (not_lt.mpr (hgood y).1)
    · exact absurd hy (not_lt.mpr (hgood y).2)
  have hz : (n : ℝ) * ((Finset.univ.filter fun y : S => bs < ‖sP (g y)‖ ∨ be < ‖eP (g y)‖).card : ℝ)
      / Fintype.card S = 0 := by
    rw [h0]; simp
  simp only [runK_scheme]
  linarith [h, hz]

open Polynomial in
/-- `hd_ckd` for a forgery under any path of at most D steps: the adversary's output path is
derived before the game ends, which is at most D derivations more. -/
theorem hd_ckd_any (g : S → Rho) (ch : Ch → (ZMod q)[X])
    (hch : ∀ c, ∃ u : Fin τ → (ZMod q)[X],
      (∀ i, ∃ d : ℕ, u i = X ^ d ∨ u i = -X ^ d) ∧ ch c = ∑ i, u i)
    (A : MV q (Fin ℓ × Fin N) →ₗ[(ZMod q)[X]] MV q (Fin k × Fin N)) (B bs be : ℝ)
    (hPt : 0 < Pt) (hmidt : 2 * midt = Pt) (hqt : 2 * Pt ≤ q)
    (hPw : 0 < Pw) (hmidw : 2 * midw = Pw) (hqw : 2 * Pw ≤ q)
    (enc : Msg → Option (MV q (Fin k × Fin N)) → MsgB)
    (henc : ∀ m m' o o', enc m o = enc m' o' → m = m' ∧ o = o')
    (ρ0 : Rho) (t : Ω0 → MV q (Fin k × Fin N)) (sk : Ω0 → MV q (Fin ℓ × Fin N))
    (sP : Rho → MV q (Fin ℓ × Fin N)) (eP : Rho → MV q (Fin k × Fin N))
    (step : Rho → Rho → Rho) (lvl : Rho → ℕ) (D : ℕ)
    (hbs : 0 ≤ bs) (hbe : 0 ≤ be)
    (hsP : ∀ a b, sP (step a b) = sP a + sP b) (heP : ∀ a b, eP (step a b) = eP a + eP b)
    (hs0 : sP ρ0 = 0) (he0 : eP ρ0 = 0) (hlvl : ∀ a b, lvl (step a b) = lvl a + 1)
    (γ : Coin → MV q (Fin ℓ × Fin N) × MV q (Fin k × Fin N)) (c0 : Coin)
    (n ns qh m mc : ℕ) (x0 : S)
    (aK : MV q (Fin k × Fin N) → AdvK (MV q (Fin k × Fin N) × MsgB × MV (q / Pw) (Fin k × Fin N))
      Ch ι Rho ((ZMod q)[X] × MV q (Fin ℓ × Fin N) × MV (q / Pw) (Fin k × Fin N)) Msg)
    (hgood : ∀ y, ‖sP (g y)‖ ≤ bs ∧ ‖eP (g y)‖ ≤ be)
    (hpk0 : ∀ ω, pkU A sP eP (t ω) ρ0 = t ω)
    (hm : ∀ ω par v, (Finset.univ.filter fun y : S =>
      pkU A sP eP (t ω) (step par (g y)) = v).card ≤ m)
    (hmc : ∀ w, (Finset.univ.filter fun c : Coin =>
      rndV q Pw midw (A (γ c).1 + (γ c).2) = w).card ≤ mc)
    (n0 : ℕ) (hn : n = n0 + D) (hfit : ∀ key, (aK key).paths n0) (hq : ∀ key, (aK key).asks qh)
    (hs : ∀ key, (aK key).signs ns)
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
          (runK (sysS g ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) enc
            (t p.2.1.1) (sk p.2.1.1) ρ0 (pkU A sP eP (t p.2.1.1))
            sP step (okD lvl D ρ0)
            (fun i => γ (str c0 ns p.2.1.2 i)) n p.2.2) p.1 lvl D ρ0 ((aK (t p.2.1.1)).close D)
            (fun _ => none) [] 0 [])) : ℝ)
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
              y.1.1.1 (extU2 ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flat lvl D ρ0 ((aK key).close D) fun _ => none) (qh + ns + 1) y)).card : ℝ)
            / (Fintype.card ((MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin (qh + ns + 1) → Ch)) * Fintype.card Ch)))
        + (((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flat lvl D ρ0 ((aK key).close D) fun _ => none) (t y.1.2.1.1) ((y.1.1, y.1.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin ns → Ch))
          - ((Finset.univ.filter fun y : (((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch) =>
          gameEvS ch A (C (Pt : ZMod q)) (rtV q Pt midt) (rndV q Pw midw) (upV q Pw)
            (pairSemi (q' := q) (1 : ℝ) zero_le_one)
            (B + τ * (D * bs) + τ * (D * be)
              + (τ * (midt + (q % Pt : ℕ)) + midw + 2 * (q % Pw : ℕ)) * Real.sqrt (k * N))
            enc ρ0 g step (okD lvl D ρ0) sk e0 (fun _ => sP) (fun _ => eP) γ c0 n ns w0 (fun key => flat lvl D ρ0 ((aK key).close D) fun _ => none) y.1.2.1 ((y.1.1, y.1.2.2), y.2)).card : ℝ)
          / Fintype.card ((((MV q (Fin k × Fin N) × MsgB) × (MV (q / Pw) (Fin k × Fin N) ⊕ Fin ns) → Ch) × (MV q (Fin k × Fin N) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))) × (Fin ns → Ch)))
        + ((ns * mc * ns + (qh + 1) * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((qh * mc * ns : ℕ) : ℝ) / Fintype.card Coin
        + ((((qh + n + 1) * m * n : ℕ) : ℝ) + 2 * (((qh + n + 1) * m * n : ℕ) : ℝ)) / Fintype.card S := by
  subst hn
  exact hd_ckd (τ := τ) g ch hch A B bs be hPt hmidt hqt hPw hmidw hqw enc henc ρ0 t sk sP eP
    step lvl D hbs hbe hsP heP hs0 he0 hlvl γ c0 (n0 + D) ns qh m mc x0
    (fun key => (aK key).close D) hgood hpk0 hm hmc
    (fun key => AdvK.close_paths D _ _ (hfit key)) (fun key => AdvK.close_asks D _ _ (hq key))
    (fun key => AdvK.close_signs D _ _ (hs key)) e0 ht w0 hinj

end final

#print axioms runK_flat
#print axioms ckd_pub_priv
#print axioms ckd_sign_commit
#print axioms hd_ckd
#print axioms hd_ckd_any
