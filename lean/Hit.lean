/-
The runs of the chained game in which a fresh tweak lands on a key it should miss.

`runGen` is a run with the hash answered by any function of the handles issued and signatures
by any function, so that `runReal` and `runSim` of `Game.lean` are two cases of it. `hitRun`
says some child got a key that was asked of the hash earlier, the base key, or the key of an
earlier handle. A run that is not a hit ends with distinct keys (`distinct_of_not_hit`), and
no handle made after a hash query has the key of that query (`hit_of_new_key`). `toA` reads the
adversary as an avoider of seeds and `hit_count` bounds the hits over N uniform seeds by
(q + N + 1)·m·N/|S|, for q hash queries and at most m seeds to a key under any parent.
-/
import Bad

open Classical

variable {Q C Rho Sg Msg Out Coin S M : Type}

/-- A run with the hash answered by `ans` from the handles issued and signatures by `sg`. -/
noncomputable def runGen (sys : Sys Q C Rho Sg Msg Coin) (ans : List Rho → Q → C)
    (sg : Rho → Msg → Coin → Sg) :
    Adv Q C Rho Sg Msg Out → List Rho → ℕ → List (Msg × Rho) → Out × List Rho × List (Msg × Rho)
  | .done o, I, _, M => (o, I, M)
  | .hash x k, I, j, M => runGen sys ans sg (k (ans I x)) I j M
  | .rand par k, I, j, M =>
    if sys.ok I par then runGen sys ans sg (k (sys.child I par)) (sys.child I par :: I) j M
    else runGen sys ans sg (k par) I j M
  | .sign μ ρ k, I, j, M =>
    if sys.may I ρ then runGen sys ans sg (k (some (sg ρ μ (sys.cs j)))) I (j + 1) ((μ, ρ) :: M)
    else runGen sys ans sg (k none) I j M

theorem runReal_gen (sys : Sys Q C Rho Sg Msg Coin) (G : Q → C) (a : Adv Q C Rho Sg Msg Out)
    (I : List Rho) (j : ℕ) (M : List (Msg × Rho)) :
    runReal sys G a I j M = runGen sys (fun _ => G) (sys.signR G) a I j M := by
  induction a generalizing I j M with
  | done o => rfl
  | hash x k ih => simp only [runReal, runGen, ih]
  | rand par k ih => simp only [runReal, runGen, ih]
  | sign μ ρ k ih => simp only [runReal, runGen, ih]

theorem runSim_gen (sys : Sys Q C Rho Sg Msg Coin) (H : Q → C) (a : Adv Q C Rho Sg Msg Out)
    (I : List Rho) (j : ℕ) (M : List (Msg × Rho)) :
    runSim sys H a I j M = runGen sys (fun I x => H (sys.φ I x)) (sys.signS H) a I j M := by
  induction a generalizing I j M with
  | done o => rfl
  | hash x k ih => simp only [runSim, runGen, ih]
  | rand par k ih => simp only [runSim, runGen, ih]
  | sign μ ρ k ih => simp only [runSim, runGen, ih]

theorem runGen_suffix (sys : Sys Q C Rho Sg Msg Coin) (ans : List Rho → Q → C)
    (sg : Rho → Msg → Coin → Sg) (a : Adv Q C Rho Sg Msg Out) (I : List Rho) (j : ℕ)
    (M : List (Msg × Rho)) : I <:+ (runGen sys ans sg a I j M).2.1 := by
  induction a generalizing I j M with
  | done o => exact List.suffix_refl I
  | hash x k ih => exact ih _ I j M
  | rand par k ih =>
    simp only [runGen]
    split_ifs
    · exact (List.suffix_cons _ I).trans (ih _ _ j M)
    · exact ih _ I j M
  | sign μ ρ' k ih =>
    simp only [runGen]
    split_ifs
    · exact ih _ I (j + 1) _
    · exact ih _ I j M

/-- Some child got a key in V or asked of the hash before it was made, the base key, or the key
of a handle issued before it. -/
def hitRun (sys : Sys Q C Rho Sg Msg Coin) (ans : List Rho → Q → C)
    (sg : Rho → Msg → Coin → Sg) (pk : Rho → M) (t : M) (kq : Q → M) :
    Adv Q C Rho Sg Msg Out → List Rho → ℕ → Finset M → Prop
  | .done _, _, _, _ => False
  | .hash x k, I, j, V => hitRun sys ans sg pk t kq (k (ans I x)) I j (insert (kq x) V)
  | .rand par k, I, j, V =>
    (sys.ok I par ∧ ((pk (sys.child I par) ∈ V ∨ pk (sys.child I par) = t
        ∨ ∃ ρ' ∈ I, pk (sys.child I par) = pk ρ')
      ∨ hitRun sys ans sg pk t kq (k (sys.child I par)) (sys.child I par :: I) j V))
    ∨ (¬ sys.ok I par ∧ hitRun sys ans sg pk t kq (k par) I j V)
  | .sign μ ρ k, I, j, V =>
    (sys.may I ρ ∧ hitRun sys ans sg pk t kq (k (some (sg ρ μ (sys.cs j)))) I (j + 1) V)
    ∨ (¬ sys.may I ρ ∧ hitRun sys ans sg pk t kq (k none) I j V)

/-- A run that is not a hit keeps the keys of its handles distinct. -/
theorem distinct_of_not_hit (sys : Sys Q C Rho Sg Msg Coin) (ans : List Rho → Q → C)
    (sg : Rho → Msg → Coin → Sg) (pk : Rho → M) (t : M) (kq : Q → M) (ρ0 : Rho)
    (a : Adv Q C Rho Sg Msg Out) (I : List Rho) (j : ℕ) (Ms : List (Msg × Rho)) (V : Finset M)
    (hd : (∀ ρ ∈ I, ∀ ρ' ∈ I, pk ρ = pk ρ' → ρ = ρ') ∧ ∀ ρ ∈ I, pk ρ = t → ρ = ρ0)
    (hh : ¬ hitRun sys ans sg pk t kq a I j V) :
    (∀ ρ ∈ (runGen sys ans sg a I j Ms).2.1, ∀ ρ' ∈ (runGen sys ans sg a I j Ms).2.1,
        pk ρ = pk ρ' → ρ = ρ')
      ∧ ∀ ρ ∈ (runGen sys ans sg a I j Ms).2.1, pk ρ = t → ρ = ρ0 := by
  induction a generalizing I j Ms V with
  | done o => exact hd
  | hash x k ih => exact ih _ I j Ms _ hd hh
  | rand par k ih =>
    simp only [hitRun, not_or, not_and] at hh
    simp only [runGen]
    by_cases ho : sys.ok I par
    · simp only [ho, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hh.1 ho
      obtain ⟨_, ht, hI⟩ := h1
      refine ih _ _ j Ms V ⟨?_, ?_⟩ h2
      · intro ρ hρ ρ' hρ' e
        rcases List.mem_cons.mp hρ with rfl | hρ <;> rcases List.mem_cons.mp hρ' with rfl | hρ'
        · rfl
        · exact absurd e (fun e => hI ⟨ρ', hρ', e⟩)
        · exact absurd e.symm (fun e => hI ⟨ρ, hρ, e⟩)
        · exact hd.1 ρ hρ ρ' hρ' e
      · intro ρ hρ e
        rcases List.mem_cons.mp hρ with rfl | hρ
        · exact absurd e ht
        · exact hd.2 ρ hρ e
    · simp only [ho, ↓reduceIte]
      exact ih _ I j Ms V hd (hh.2 ho)
  | sign μ ρ k ih =>
    simp only [hitRun, not_or, not_and] at hh
    simp only [runGen]
    by_cases hi : sys.may I ρ
    · simp only [hi, ↓reduceIte]
      exact ih _ I (j + 1) ((μ, ρ) :: Ms) V hd (hh.1 hi)
    · simp only [hi, ↓reduceIte]
      exact ih _ I j Ms V hd (hh.2 hi)

theorem hitRun_mono (sys : Sys Q C Rho Sg Msg Coin) (ans : List Rho → Q → C)
    (sg : Rho → Msg → Coin → Sg) (pk : Rho → M) (t : M) (kq : Q → M)
    (a : Adv Q C Rho Sg Msg Out) (I : List Rho) (j : ℕ) (V V' : Finset M) (hV : V ⊆ V')
    (h : hitRun sys ans sg pk t kq a I j V) : hitRun sys ans sg pk t kq a I j V' := by
  induction a generalizing I j V V' with
  | done o => exact h
  | hash x k ih => exact ih _ I j _ _ (Finset.insert_subset_insert _ hV) h
  | rand par k ih =>
    simp only [hitRun] at h ⊢
    rcases h with ⟨ho, h | h⟩ | ⟨ho, h⟩
    · rcases h with h | h
      · exact Or.inl ⟨ho, Or.inl (Or.inl (hV h))⟩
      · exact Or.inl ⟨ho, Or.inl (Or.inr h)⟩
    · exact Or.inl ⟨ho, Or.inr (ih _ _ j V V' hV h)⟩
    · exact Or.inr ⟨ho, ih _ I j V V' hV h⟩
  | sign μ ρ k ih =>
    simp only [hitRun] at h ⊢
    rcases h with ⟨hi, h⟩ | ⟨hi, h⟩
    · exact Or.inl ⟨hi, ih _ I (j + 1) V V' hV h⟩
    · exact Or.inr ⟨hi, ih _ I j V V' hV h⟩

/-- If a handle made during the run has a key in V, the run is a hit. -/
theorem hit_of_new_key (sys : Sys Q C Rho Sg Msg Coin) (ans : List Rho → Q → C)
    (sg : Rho → Msg → Coin → Sg) (pk : Rho → M) (t : M) (kq : Q → M)
    (a : Adv Q C Rho Sg Msg Out) (I : List Rho) (j : ℕ) (Ms : List (Msg × Rho)) (V : Finset M)
    (E : List Rho) (hE : (runGen sys ans sg a I j Ms).2.1 = E ++ I)
    (h : ∃ ρ ∈ E, pk ρ ∈ V) : hitRun sys ans sg pk t kq a I j V := by
  induction a generalizing I j Ms V E with
  | done o =>
    simp only [runGen] at hE
    have : E = [] := List.append_left_eq_self.mp hE.symm
    obtain ⟨ρ, hρ, _⟩ := h
    rw [this] at hρ
    exact absurd hρ (List.not_mem_nil)
  | hash x k ih =>
    simp only [hitRun]
    simp only [runGen] at hE
    obtain ⟨ρ, hρ, hv⟩ := h
    exact ih _ I j Ms _ E hE ⟨ρ, hρ, Finset.mem_insert_of_mem hv⟩
  | rand par k ih =>
    simp only [hitRun]
    simp only [runGen] at hE
    by_cases ho : sys.ok I par
    · simp only [ho, ↓reduceIte] at hE
      refine Or.inl ⟨ho, ?_⟩
      obtain ⟨E', hE'⟩ := runGen_suffix sys ans sg (k (sys.child I par)) (sys.child I par :: I) j Ms
      have e : E = E' ++ [sys.child I par] := by
        apply List.append_cancel_right (bs := I)
        rw [← hE, ← hE']
        simp
      obtain ⟨ρ, hρ, hv⟩ := h
      rw [e] at hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact Or.inr (ih _ _ j Ms V E' hE'.symm ⟨ρ, hρ, hv⟩)
      · rw [List.mem_singleton.mp hρ] at hv
        exact Or.inl (Or.inl hv)
    · simp only [ho, ↓reduceIte] at hE
      exact Or.inr ⟨ho, ih _ I j Ms V E hE h⟩
  | sign μ ρ k ih =>
    simp only [hitRun]
    simp only [runGen] at hE
    by_cases hi : sys.may I ρ
    · simp only [hi, ↓reduceIte] at hE
      exact Or.inl ⟨hi, ih _ I (j + 1) ((μ, ρ) :: Ms) V E hE h⟩
    · simp only [hi, ↓reduceIte] at hE
      exact Or.inr ⟨hi, ih _ I j Ms V E hE h⟩

theorem Avoid.le_mono {α : Type} (t : Avoid α) (q q' : ℕ) (hq : q ≤ q') (h : t.le q) :
    t.le q' := by
  induction t with
  | done => trivial
  | next T k ih => exact ⟨h.1.trans hq, fun a => ih a (h.2 a)⟩

section avoid
variable [Fintype S]

/-- The adversary as an avoider of seeds: before a child is made it names the seeds whose child
would have a key asked of the hash so far, the base key, or the key of a handle issued. -/
noncomputable def toA (g : S → Rho) (root : Rho) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (cs : ℕ → Coin) (ans : List Rho → Q → C) (sg : Rho → Msg → Coin → Sg) (pk : Rho → M) (t : M)
    (kq : Q → M) : Adv Q C Rho Sg Msg Out → List Rho → ℕ → Finset M → Avoid S
  | .done _, _, _, _ => .done
  | .hash x k, I, j, V => toA g root step ok cs ans sg pk t kq (k (ans I x)) I j (insert (kq x) V)
  | .rand par k, I, j, V =>
    if ok I par then
      .next (Finset.univ.filter fun y => pk (step par (g y)) ∈ V ∨ pk (step par (g y)) = t
          ∨ ∃ ρ' ∈ I, pk (step par (g y)) = pk ρ')
        fun y => toA g root step ok cs ans sg pk t kq (k (step par (g y))) (step par (g y) :: I) j V
    else toA g root step ok cs ans sg pk t kq (k par) I j V
  | .sign μ ρ k, I, j, V =>
    if ρ = root ∨ ρ ∈ I then toA g root step ok cs ans sg pk t kq (k (some (sg ρ μ (cs j)))) I (j + 1) V
    else toA g root step ok cs ans sg pk t kq (k none) I j V

/-- A hit of the run is a hit of the avoider on the seeds still to come. -/
theorem hit_toA (g : S → Rho) (sys : Sys Q C Rho Sg Msg Coin) (ans : List Rho → Q → C)
    (sg : Rho → Msg → Coin → Sg) (pk : Rho → M) (t : M) (kq : Q → M) (xs : ℕ → S) (N : ℕ)
    (hρ : ∀ i < N, sys.ρs i = g (xs i))
    (a : Adv Q C Rho Sg Msg Out) (I : List Rho) (j : ℕ) (V : Finset M) (m : ℕ)
    (hN : I.length + m ≤ N) (hfit : a.fits m)
    (h : hitRun sys ans sg pk t kq a I j V) :
    (toA g sys.root sys.step sys.ok sys.cs ans sg pk t kq a I j V).hit m
      (fun i : Fin m => xs (I.length + i)) := by
  induction a generalizing I j V m with
  | done o => exact h.elim
  | hash x k ih =>
    simp only [toA]
    exact ih _ I j _ m hN (hfit _) h
  | rand par k ih =>
    simp only [hitRun] at h
    simp only [toA]
    cases m with
    | zero => exact hfit.elim
    | succ m =>
      by_cases ho : sys.ok I par
      · simp only [ho, ↓reduceIte]
        have hc : sys.child I par = sys.step par (g (xs I.length)) := by
          unfold Sys.child
          rw [hρ I.length (by omega)]
        have h0 : xs (I.length + ((0 : Fin (m + 1)) : ℕ)) = xs I.length := by simp
        have ht : Fin.tail (fun i : Fin (m + 1) => xs (I.length + i))
            = fun i : Fin m => xs ((sys.step par (g (xs I.length)) :: I).length + i) := by
          funext i
          simp only [Fin.tail, Fin.val_succ, List.length_cons]
          congr 1
          omega
        simp only [Avoid.hit]
        rw [h0, ht]
        rcases h with ⟨_, h | h⟩ | ⟨hn, _⟩
        · left
          rw [hc] at h
          simpa using h
        · right
          rw [hc] at h
          exact ih _ _ j V m (by simp only [List.length_cons]; omega) (hfit _) h
        · exact absurd ho hn
      · simp only [ho, ↓reduceIte]
        rcases h with ⟨hy, _⟩ | ⟨_, h⟩
        · exact absurd hy ho
        · exact ih _ I j V (m + 1) hN (Adv.fits_succ _ _ (hfit _)) h
  | sign μ ρ k ih =>
    simp only [hitRun] at h
    simp only [toA]
    by_cases hi : ρ = sys.root ∨ ρ ∈ I
    · simp only [hi, ↓reduceIte]
      rcases h with ⟨_, h⟩ | ⟨hn, _⟩
      · exact ih _ I (j + 1) V m hN (hfit _) h
      · exact absurd hi hn
    · simp only [hi, ↓reduceIte]
      rcases h with ⟨hy, _⟩ | ⟨_, h⟩
      · exact absurd hy hi
      · exact ih _ I j V m hN (hfit _) h

/-- The avoider names at most (|V| + q + 1 + |I| + n)·m seeds before each value. -/
theorem toA_le (g : S → Rho) (root : Rho) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop)
    (cs : ℕ → Coin) (ans : List Rho → Q → C) (sg : Rho → Msg → Coin → Sg) (pk : Rho → M) (t : M)
    (kq : Q → M) (m : ℕ)
    (hm : ∀ par v, (Finset.univ.filter fun y : S => pk (step par (g y)) = v).card ≤ m)
    (a : Adv Q C Rho Sg Msg Out) (I : List Rho) (j : ℕ) (V : Finset M) (q n : ℕ)
    (hq : a.asks q) (hfit : a.fits n) :
    (toA g root step ok cs ans sg pk t kq a I j V).le ((V.card + q + 1 + I.length + n) * m) := by
  induction a generalizing I j V q n with
  | done o => trivial
  | hash x k ih =>
    cases q with
    | zero => exact hq.elim
    | succ q =>
      simp only [toA]
      refine Avoid.le_mono _ _ _ (Nat.mul_le_mul_right _ ?_) (ih _ I j _ q n (hq _) (hfit _))
      have := Finset.card_insert_le (kq x) V
      omega
  | rand par k ih =>
    cases n with
    | zero => exact hfit.elim
    | succ n =>
      simp only [toA]
      by_cases ho : ok I par
      · simp only [ho, ↓reduceIte]
        refine ⟨?_, fun y => ?_⟩
        · let idx : Finset M := insert t (V ∪ (I.map pk).toFinset)
          have hsub : (Finset.univ.filter fun y => pk (step par (g y)) ∈ V
                ∨ pk (step par (g y)) = t ∨ ∃ ρ' ∈ I, pk (step par (g y)) = pk ρ')
              ⊆ idx.biUnion fun v => Finset.univ.filter fun y : S => pk (step par (g y)) = v := by
            intro y hy
            have hy' := (Finset.mem_filter.mp hy).2
            refine Finset.mem_biUnion.mpr ⟨pk (step par (g y)), ?_,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            simp only [idx, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map]
            rcases hy' with h | h | ⟨ρ', hρ', h⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨ρ', hρ', h.symm⟩)
          have hidx : idx.card ≤ V.card + 1 + I.length := by
            have h1 := Finset.card_insert_le t (V ∪ (I.map pk).toFinset)
            have h2 := Finset.card_union_le V (I.map pk).toFinset
            have h3 := List.toFinset_card_le (I.map pk)
            simp only [List.length_map] at h3
            show (insert t (V ∪ (I.map pk).toFinset)).card ≤ V.card + 1 + I.length
            omega
          calc _ ≤ (idx.biUnion fun v =>
                  Finset.univ.filter fun y : S => pk (step par (g y)) = v).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ v ∈ idx, (Finset.univ.filter fun y : S => pk (step par (g y)) = v).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ idx, m := Finset.sum_le_sum fun v _ => hm par v
            _ = idx.card * m := by simp
            _ ≤ (V.card + (q) + 1 + I.length + (n + 1)) * m :=
                Nat.mul_le_mul_right _ (by omega)
        · refine Avoid.le_mono _ _ _ (Nat.mul_le_mul_right _ ?_) (ih _ _ j V q n (hq _) (hfit _))
          simp only [List.length_cons]
          omega
      · simp only [ho, ↓reduceIte]
        exact Avoid.le_mono _ _ _ (Nat.mul_le_mul_right _ (by omega)) (ih _ I j V q n (hq _) (hfit _))
  | sign μ ρ k ih =>
    simp only [toA]
    split_ifs
    · exact ih _ I (j + 1) V q n (hq _) (hfit _)
    · exact ih _ I j V q n (hq _) (hfit _)

/-- The hits over N uniform seeds: at most (q + N + 1)·m·N/|S| of them, for an adversary that
asks the hash q times and for at most N tweaks, when at most m seeds give one key under any
parent. `sysOf f` is the system whose fresh tweaks are g of the seeds f. -/
theorem hit_count (g : S → Rho) (N : ℕ) (sysOf : (Fin N → S) → Sys Q C Rho Sg Msg Coin)
    (root : Rho) (step : Rho → Rho → Rho) (ok : List Rho → Rho → Prop) (cs : ℕ → Coin)
    (hroot : ∀ f, (sysOf f).root = root) (hstep : ∀ f, (sysOf f).step = step) (hok : ∀ f, (sysOf f).ok = ok)
    (hcs : ∀ f, (sysOf f).cs = cs)
    (hρ : ∀ f i (hi : i < N), (sysOf f).ρs i = g (f ⟨i, hi⟩))
    (ans : List Rho → Q → C) (sg : Rho → Msg → Coin → Sg) (pk : Rho → M) (t : M) (kq : Q → M)
    (m : ℕ) (hm : ∀ par v, (Finset.univ.filter fun y : S => pk (step par (g y)) = v).card ≤ m)
    (x0 : S) (a : Adv Q C Rho Sg Msg Out) (q : ℕ) (hq : a.asks q) (hfit : a.fits N) :
    (Finset.univ.filter fun f : Fin N → S =>
        hitRun (sysOf f) ans sg pk t kq a [] 0 ∅).card * Fintype.card S
      ≤ (q + N + 1) * m * N * Fintype.card S ^ N := by
  let T := toA g root step ok cs ans sg pk t kq a [] 0 ∅
  have hsub : (Finset.univ.filter fun f : Fin N → S =>
        hitRun (sysOf f) ans sg pk t kq a [] 0 ∅)
      ⊆ Finset.univ.filter fun f : Fin N → S => T.hit N f := by
    intro f hf
    have hb := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := hit_toA g (sysOf f) ans sg pk t kq (str x0 N f) N
      (fun i hi => by rw [hρ f i hi]; simp [str, hi]) a [] 0 ∅ N (by simp) hfit hb
    rw [hroot, hstep, hok, hcs] at this
    have e : (fun i : Fin N => str x0 N f (([] : List Rho).length + i)) = f := by
      funext i
      simp [str]
    rw [e] at this
    exact this
  have hle : T.le ((q + N + 1) * m) := by
    refine Avoid.le_mono _ _ _ (Nat.mul_le_mul_right _ ?_)
      (toA_le g root step ok cs ans sg pk t kq m hm a [] 0 ∅ q N hq hfit)
    simp
    omega
  calc _ ≤ (Finset.univ.filter fun f : Fin N → S => T.hit N f).card * Fintype.card S :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (q + N + 1) * m * N * Fintype.card S ^ N := by
        convert avoid_count T ((q + N + 1) * m) N hle

end avoid

#print axioms distinct_of_not_hit
#print axioms hit_of_new_key
#print axioms hit_count
