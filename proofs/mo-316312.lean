import OMAStatements.S_mo_316312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316312.main := by
  intro n α w hw hα0 hα1 t
  have hw0 : 0 < w := by linarith
  have h1α : 0 < 1 - α := by linarith
  have ht : 0 < t := lt_min zero_lt_one (div_pos hα0 (mul_pos hw0 h1α))
  have ht1 : t ≤ 1 := min_le_left _ _
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _), Finset.sum_mul]
  calc
    ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
        (n.choose i : ℝ) * w ^ i * t ^ (α * n)
      ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
          (n.choose i : ℝ) * (w * t) ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        have hile : (i : ℝ) ≤ α * n := (Finset.mem_filter.mp hi).2
        have hpow : t ^ (α * n) ≤ t ^ i := by
          calc
            t ^ (α * n) ≤ t ^ (i : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht ht1 hile
            _ = t ^ i := Real.rpow_natCast t i
        have hnonneg : 0 ≤ (n.choose i : ℝ) * w ^ i := by positivity
        calc
          (n.choose i : ℝ) * w ^ i * t ^ (α * n)
            ≤ (n.choose i : ℝ) * w ^ i * t ^ i := mul_le_mul_of_nonneg_left hpow hnonneg
          _ = (n.choose i : ℝ) * (w * t) ^ i := by rw [mul_pow]; ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (w * t) ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i _ _
        positivity
    _ = (1 + w * t) ^ n := by
        rw [add_comm 1 (w * t), add_pow]
        apply Finset.sum_congr rfl
        intro i _
        simp [mul_comm]
