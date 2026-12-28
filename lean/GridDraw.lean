/-
`draw_event` for the sampler on the grid.

A draw is a grid point of the punctured disc, `Pts h N`, and its output is `out`. The law of
the output is P c = ncnt c / nDisc (`law_grid`). `grid_event`: for |ι| ≤ 1152·2^20 uniform
draws, h = 2^-127 and 4095 ≤ w ≤ 2^41, every event of the outputs has its chance within 2^-74
of the sum of Π Q over the event inside the box, Q c = `Qid w c`.
-/
import PairBound
import Draw

open MeasureTheory Finset

noncomputable section

open Classical in
/-- The grid points of the punctured disc. -/
def discPts (h : ℝ) (N : ℕ) : Finset (ℤ × ℤ) :=
  (box N).filter fun k => 0 < nsq (pt h k) ∧ nsq (pt h k) < 1

/-- A draw of the sampler. -/
abbrev Pts (h : ℝ) (N : ℕ) : Type := ↥(discPts h N)

theorem card_Pts (h : ℝ) (N : ℕ) : Fintype.card (Pts h N) = nDisc h N := by
  rw [Fintype.card_coe]
  rfl

open Classical in
theorem law_grid (h : ℝ) (N : ℕ) (out : ℤ × ℤ → ℤ × ℤ) (c : ℤ × ℤ) :
    law (fun ω : Pts h N => out ω.1) c = (ncnt h N out c : ℝ) / nDisc h N := by
  unfold law
  rw [card_Pts]
  congr 2
  have e : (univ.filter fun ω : Pts h N => out ω.1 = c).card
      = ((univ.filter fun ω : Pts h N => out ω.1 = c).image Subtype.val).card :=
    (card_image_of_injective _ Subtype.val_injective).symm
  rw [e]
  unfold ncnt
  congr 1
  ext k
  constructor
  · intro hk
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hk
    have ho := (mem_filter.mp hω).2
    obtain ⟨hb, h0, h1⟩ := mem_filter.mp ω.2
    exact mem_filter.mpr ⟨hb, h0, h1, ho⟩
  · intro hk
    obtain ⟨hb, h0, h1, ho⟩ := mem_filter.mp hk
    exact mem_image.mpr ⟨⟨k, mem_filter.mpr ⟨hb, h0, h1⟩⟩,
      mem_filter.mpr ⟨mem_univ _, ho⟩, rfl⟩

/-- The ideal weight of a cell. -/
def Qid (w : ℝ) (c : ℤ × ℤ) : ℝ := (volume (pre w (cell c))).toReal / Real.pi

open Classical in
/-- What `draw_event` asks of the sampler on the grid. -/
theorem grid_facts {h w δ : ℝ} {N : ℕ}
    {out : ℤ × ℤ → ℤ × ℤ} (hh : 0 < h) (hNe : N = 2 ^ 127) (hN : (N : ℝ) * h = 1)
    (hw : 4095 ≤ w) (hw41 : w ≤ 2 ^ 41) (hδ0 : 0 < δ) (hδ : δ ≤ h)
    (hlo : ∀ c, ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellM δ c → out k = c)
    (hhi : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k)) :
    Nonempty (Pts h N) ∧ ∃ M : ℕ, (∀ ω : Pts h N, out ω.1 ∈ boxI M) ∧
      (∀ c ∈ boxI M, 0 < Qid w c) ∧ ∑ c ∈ boxI M, Qid w c ≤ 1 ∧
      ∑ c ∈ boxI M, law (fun ω : Pts h N => out ω.1) c ^ 2 / Qid w c
        ≤ 1 + (1 / 2 : ℝ) ^ 178 ∧
      1 - ∑ c ∈ boxI M, Qid w c ≤ (1 / 2 : ℝ) ^ 253 := by
  have hw96 : w ≤ 2 ^ 96 := hw41.trans (by norm_num)
  have hNr : (N : ℝ) = 2 ^ 127 := by rw [hNe]; norm_num
  obtain ⟨M, f0, f1, f2, f3, f4, f5⟩ := pair_bound hh hNe hN hw hw96 hδ0 hδ hlo hhi
  have hne : Nonempty (Pts h N) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have h0 : (nDisc h N : ℝ) = 0 := by
      rw [← card_Pts]
      exact_mod_cast Fintype.card_eq_zero
    simp [h0] at f1
  refine ⟨hne, M, fun ω => ?_, f2, f3, ?_, ?_⟩
  · obtain ⟨hb, h0, h1⟩ := mem_filter.mp ω.2
    exact f0 ω.1 hb h0 h1
  · simp only [law_grid]
    refine f4.trans (add_le_add le_rfl ?_)
    rw [h_sq hN hNr]
    exact two_178 hw41
  · rw [h_sq hN hNr] at f5
    exact f5.trans_eq (by norm_num)

open Classical in
theorem grid_event {ι : Type} [Fintype ι] [DecidableEq ι] {h w δ : ℝ} {N : ℕ}
    {out : ℤ × ℤ → ℤ × ℤ} (hh : 0 < h) (hNe : N = 2 ^ 127) (hN : (N : ℝ) * h = 1)
    (hw : 4095 ≤ w) (hw41 : w ≤ 2 ^ 41) (hδ0 : 0 < δ) (hδ : δ ≤ h)
    (hlo : ∀ c, ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellM δ c → out k = c)
    (hhi : ∀ k ∈ box N, 0 < nsq (pt h k) → nsq (pt h k) < 1 →
      ymap w (pt h k) ∈ cellP δ (out k))
    (hk : Fintype.card ι ≤ 1152 * 2 ^ 20) :
    ∃ M : ℕ, ∀ E : Finset (ι → ℤ × ℤ),
      |((univ.filter fun ω : ι → Pts h N => (fun i => out (ω i).1) ∈ E).card : ℝ)
            / Fintype.card (ι → Pts h N)
          - ∑ g ∈ E.filter (fun g => g ∈ Fintype.piFinset fun _ : ι => boxI M),
              ∏ i, Qid w (g i)|
        ≤ (1 / 2 : ℝ) ^ 74 := by
  obtain ⟨hne, M, hT, f2, f3, hx, -⟩ := grid_facts hh hNe hN hw hw41 hδ0 hδ hlo hhi
  exact ⟨M, fun E => draw_event (fun ω : Pts h N => out ω.1) (boxI M) hT _ f2 f3 hx hk E⟩

end

#print axioms grid_event
