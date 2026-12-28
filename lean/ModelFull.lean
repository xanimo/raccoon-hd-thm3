/-
A guard on the model files.

Each model is a theorem applied to named arguments. A named application that leaves an
explicit argument out is still accepted, as a function of what is missing, and its
`#print axioms` line is the same, so that a model builds does not by itself say every
hypothesis was given. Each lemma here takes a model apart as the conclusion it should be,
which fails for a function. If a hypothesis is added to a statement and not to its model,
this file stops building.
-/
import Model
import ModelWalk
import ModelRest
import ModelTpow2

/-- `Model.lean`: the conclusion of `hd_all_retry`, some table and box with the bound. -/
theorem model_is_conclusion : True := by
  obtain ⟨_Gh0, _M, ⟨_hrange, _houtside⟩, hle⟩ := hd_all_retry_model
  have _ := hle.trans le_rfl
  trivial

/-- `ModelTpow2.lean`: the same at the set's numbers. -/
theorem tpow2_is_conclusion : True := by
  obtain ⟨_Gh0, _M, ⟨_hrange, _houtside⟩, hle⟩ := hd_all_retry_tpow2
  have _ := hle.trans le_rfl
  trivial

/-- `ModelWalk.lean`: the conclusion of `hd_kdf_walk`, one inequality. -/
theorem walk_is_conclusion : True := by
  have h := hd_kdf_walk_model
  have _ := h.trans le_rfl
  trivial

/-- `ModelRest.lean`: `hd_kdf_hard` gives some table with one inequality. -/
theorem hard_is_conclusion : True := by
  obtain ⟨_Gh0, hle⟩ := hd_kdf_hard_model
  have _ := hle.trans le_rfl
  trivial

/-- `hd_ckd_loop` gives some box with one inequality. -/
theorem loop_is_conclusion : True := by
  obtain ⟨_M, hle⟩ := hd_ckd_loop_model
  have _ := hle.trans le_rfl
  trivial

/-- `hd_ckd_any` gives one inequality. -/
theorem any_is_conclusion : True := by
  have h := hd_ckd_any_model
  have _ := h.trans le_rfl
  trivial

/-- `hd_final` gives one inequality. -/
theorem final_is_conclusion : True := by
  have h := hd_final_model
  have _ := h.trans le_rfl
  trivial
