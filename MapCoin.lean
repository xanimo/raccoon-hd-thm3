/-
The terms of the hd theorem depend on the coins only through π, for γ = γ' ∘ π.

π : Coin → Coin' sends a coin to what the signer makes of it. `str_map`, `bH_map`, `uniB_map`
and `hsmp_map`: the stream of coins, the hash-only algorithm of the game, and the samples of
Hint-MLWE with coins in Coin and masks γ' ∘ π are those with coins π ∘ cs in Coin' and masks γ'.
-/
import Hmlwe
import Cost

open Classical

theorem str_map {Coin Coin' : Type} (π : Coin → Coin') (c0 : Coin) (N : ℕ) (f : Fin N → Coin)
    (i : ℕ) : str (π c0) N (π ∘ f) i = π (str c0 N f i) := by
  unfold str
  split_ifs <;> rfl

section bh
variable {Kq W Sg Msg Coin Coin' C Out : Type}

theorem bH_map (π : Coin → Coin') (key : Msg → Kq) (Wh : Coin' → C → W) (sgh : Coin' → C → Sg)
    (N : ℕ) (w0 : W) (cs : ℕ → Coin) (fk : (Out × ℕ × List Msg) × (ℕ → W) → Kq)
    (fw : (Out × ℕ × List Msg) × (ℕ → W) → W) (a : SA Kq W C Sg Msg Out) (n : ℕ) (wc : ℕ → W)
    (M : List Msg) (mm : Kq × (W ⊕ Fin N) → Option C) :
    bH key (fun c => Wh (π c)) (fun c => sgh (π c)) N w0 cs fk fw a n wc M mm
      = bH key Wh sgh N w0 (fun i => π (cs i)) fk fw a n wc M mm := by
  induction a generalizing n wc M mm with
  | done o => simp only [bH]
  | hash κ w k ih =>
    simp only [bH]
    cases mm (κ, swp wc N n (.inl w)) with
    | some c => exact ih c n wc M mm
    | none =>
      simp only
      congr 1
      funext c
      exact ih c n wc M _
  | sign μ k ih =>
    simp only [bH]
    cases mm (key μ, dpt N w0 n) with
    | some c => exact ih _ _ _ _ mm
    | none =>
      simp only
      congr 1
      funext c
      exact ih _ _ _ _ _

end bh

section ev
variable {R L M W Msg MsgB Rho Ch Coin Coin' Ω0 S : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup W]

theorem hintOf_map (π : Coin → Coin') (ch : Ch → R) (s : L) (e : M) (γ : Coin' → L × M)
    (c : Coin) (x : Ch) : hintOf ch s e (γ ∘ π) c x = hintOf ch s e γ (π c) x := rfl

theorem hsmp_map (π : Coin → Coin') (ch : Ch → R) (s : L) (e : M) (γ : Coin' → L × M)
    (c0 : Coin) (N : ℕ) (f : Fin N → Coin) (d : ℕ → Ch) :
    hsmp ch s e (γ ∘ π) (str c0 N f) d = hsmp ch s e γ (str (π c0) N (π ∘ f)) d := by
  funext i
  simp only [hsmp, hintOf_map, str_map]

theorem uniB_map (π : Coin → Coin') (ch : Ch → R) (A : L →ₗ[R] M) (p : R) (rt : M → M)
    (rnd : M → W) (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin' → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W)))
    (ω : M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) :
    uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' (γ ∘ π) c0 n ns w0 a ω
      = uniB ch A p rt rnd enc ρ0 g step ok sk e0 s' e' γ (π c0) n ns w0 a
          (ω.1, (ω.2.1, π ∘ ω.2.2)) := by
  unfold uniB bHΩ
  simp only [hintOf_map]
  refine (bH_map π (fun μ => (ω.1, μ))
    (fun c x => rnd (A (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).1 - ch x • ω.1
      + (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).2))
    (fun c x => hintSg A p rt rnd ω.1 (ch x) (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).1
      (hintOf ch (sk ω.2.1.1) (e0 ω.2.1.1) γ c x).2)
    ns w0 (str c0 ns ω.2.2) _ _ _ 0 (fun _ => w0) [] (fun _ => none)).trans ?_
  congr 1
  funext i
  exact (str_map π c0 ns ω.2.2 i).symm

theorem mask_map (π : Coin → Coin') (γ : Coin' → L × M) (c0 : Coin) (N : ℕ)
    (f : Fin N → Coin) :
    (fun i => (γ ∘ π) (str c0 N f i)) = fun i => γ (str (π c0) N (π ∘ f) i) := by
  funext i
  simp only [Function.comp, str_map]

theorem extU2_map [Inhabited Ch] (π : Coin → Coin') (ch : Ch → R) (A : L →ₗ[R] M) (p : R)
    (rt : M → M) (rnd : M → W) (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ)
    (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin' → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W)))
    (Qn : ℕ) (y : ((M × ((Ω0 × (Fin n → S)) × (Fin ns → Coin))) × (Fin Qn → Ch)) × Ch) :
    extU2 ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' (γ ∘ π) c0 n ns w0 a Qn y
      = extU2 ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ (π c0) n ns w0 a Qn
          (((y.1.1.1, (y.1.1.2.1, π ∘ y.1.1.2.2)), y.1.2), y.2) := by
  unfold extU2
  rw [ext2_eq, ext2_eq, uniB_map π]

theorem gameEvS_map [Inhabited Ch] (π : Coin → Coin') (ch : Ch → R) (A : L →ₗ[R] M) (p : R)
    (rt : M → M) (rnd : M → W) (up : W → M) (Nm : AddGroupSeminorm (L × M)) (Br : ℝ)
    (enc : Msg → Option M → MsgB) (ρ0 : Rho) (g : S → Rho)
    (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (sk : Ω0 → L) (e0 : Ω0 → M) (s' : Ω0 → Rho → L) (e' : Ω0 → Rho → M) (γ : Coin' → L × M)
    (c0 : Coin) (n ns : ℕ) (w0 : W)
    (a : M → Adv (M × MsgB × W) Ch Rho (R × L × W) Msg (Msg × Rho × (R × L × W))) (key : M)
    (y : (((M × MsgB) × (W ⊕ Fin ns) → Ch) × ((Ω0 × (Fin n → S)) × (Fin ns → Coin)))
      × (Fin ns → Ch)) :
    gameEvS ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' (γ ∘ π) c0 n ns w0 a key y
      = gameEvS ch A p rt rnd up Nm Br enc ρ0 g step ok sk e0 s' e' γ (π c0) n ns w0 a key
          ((y.1.1, (y.1.2.1, π ∘ y.1.2.2)), y.2) := by
  unfold gameEvS
  rw [hsmp_map]

end ev

#print axioms bH_map
#print axioms uniB_map
#print axioms hsmp_map
#print axioms extU2_map
#print axioms gameEvS_map
