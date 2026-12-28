/-
A master's seedA. `hd_all` and the three after it fix the matrix A before the hardened hash,
and a master draws seedA with its secret from one hash output. With seedA a uniform part of
that output, independent of the rest, the chance of an event is the mean over seedA of its
chance at each matrix, so a bound at every A gives the mean of the bounds.
-/
import KdfHard

open Classical

/-- The chance of W over a pair is at most the mean of bounds on its chance at each first
part. -/
theorem avg_first {Sa Ω : Type} [Fintype Sa] [Fintype Ω] (W : Sa → Ω → Prop) (b : Sa → ℝ)
    (h : ∀ a, (Fintype.card {ω : Ω // W a ω} : ℝ) / Fintype.card Ω ≤ b a) :
    (Fintype.card {x : Sa × Ω // W x.1 x.2} : ℝ) / Fintype.card (Sa × Ω)
      ≤ (∑ a, b a) / Fintype.card Sa := by
  have e : Fintype.card {x : Sa × Ω // W x.1 x.2}
      = ∑ a, Fintype.card {ω : Ω // W a ω} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun y => ⟨(y.1, y.2.1), y.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [e, Fintype.card_prod, Nat.cast_mul, Nat.cast_sum, mul_comm, ← div_div, Finset.sum_div]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

section seedA
variable {Sa Qh Ch' Q C Cn Sd K ιh : Type} [Fintype Sa] [Fintype Qh] [Fintype Ch'] [Fintype Q]
  [Fintype C] [Fintype Cn] [Fintype Sd] [Fintype K]

/-- `hardPr` with a uniform seedA drawn beside the hash, the coins and the secret. -/
noncomputable def hardPrA (W : Sa → (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop)
    (xs : K → ιh → Qh) : ℝ :=
  (Fintype.card {p : Sa × ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K)) //
      W p.1 p.2.1 p.2.2.1.1 p.2.2.1.2.1 p.2.2.1.2.2 fun i => p.2.1 (xs p.2.2.2 i)} : ℝ)
    / Fintype.card (Sa × ((Qh → Ch') × (((Q → C) × (Cn × Sd)) × K)))

/-- A bound on `hardPr` at every seedA gives its mean as a bound on `hardPrA`. -/
theorem hardPrA_le (W : Sa → (Qh → Ch') → (Q → C) → Cn → Sd → (ιh → Ch') → Prop)
    (xs : K → ιh → Qh) (b : Sa → ℝ) (h : ∀ a, hardPr (W a) xs ≤ b a) :
    hardPrA W xs ≤ (∑ a, b a) / Fintype.card Sa := by
  have h' := avg_first (Ω := (Qh → Ch') × (((Q → C) × (Cn × Sd)) × K))
    (fun a p => W a p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 fun i => p.1 (xs p.2.2 i)) b
    (fun a => by
      have := h a
      unfold hardPr at this
      convert this)
  unfold hardPrA
  convert h'

end seedA

#print axioms avg_first
#print axioms hardPrA_le
