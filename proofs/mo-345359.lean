import OMAStatements.S_mo_345359
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345359.main) := by
  intro h
  have hchar : ringChar (ZMod 2) ≠ 0 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  obtain ⟨a, ha_ne, h_eq⟩ := h (ZMod 2) hchar 2 le_rfl
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at h_eq
  have hxy : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x + y ≠ x * y := by decide
  exact hxy (a 0) (a 1) (ha_ne 0) (ha_ne 1) h_eq
