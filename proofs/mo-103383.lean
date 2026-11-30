import OMAStatements.S_mo_103383
import Mathlib

private lemma abs_sub_round_le_abs_sub_int (y : ℝ) (z : ℤ) :
    |y - (round y : ℝ)| ≤ |y - (z : ℝ)| := by
  by_cases h : z = round y
  · rw [h]
  · have h1 : (1 : ℤ) ≤ |z - round y| := Int.one_le_abs (sub_ne_zero.mpr h)
    have h1' : (1 : ℝ) ≤ |(z : ℝ) - (round y : ℝ)| := by
      have hcast : (1 : ℝ) ≤ ((|z - round y| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs, Int.cast_sub] using hcast
    have h2 : |y - (round y : ℝ)| ≤ 1 / 2 := abs_sub_round y
    have htri : |(z : ℝ) - (round y : ℝ)| ≤ |(z : ℝ) - y| + |y - (round y : ℝ)| :=
      abs_sub_le (z : ℝ) y (round y : ℝ)
    rw [abs_sub_comm (z : ℝ) y] at htri
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_103383.main := by
  intro d x N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let box : Fin (N ^ d + 1) → (Fin d → Fin N) := fun k i =>
    ⟨Int.toNat ⌊Int.fract ((k.val : ℝ) * x i) * (N : ℝ)⌋, by
      have hy0 : 0 ≤ Int.fract ((k.val : ℝ) * x i) * (N : ℝ) :=
        mul_nonneg (Int.fract_nonneg _) hN_pos.le
      have hyN : Int.fract ((k.val : ℝ) * x i) * (N : ℝ) < (N : ℝ) := by
        simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one ((k.val : ℝ) * x i)) hN_pos
      have hfl0 : 0 ≤ ⌊Int.fract ((k.val : ℝ) * x i) * (N : ℝ)⌋ :=
        Int.floor_nonneg.mpr hy0
      have hflN : ⌊Int.fract ((k.val : ℝ) * x i) * (N : ℝ)⌋ < (N : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hyN)
      exact (Int.toNat_lt hfl0).mpr hflN⟩
  have hcard : Fintype.card (Fin d → Fin N) < Fintype.card (Fin (N ^ d + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨u, v, huv, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have ⟨a, b, hab, hab_box⟩ : ∃ a b : Fin (N ^ d + 1), a < b ∧ box a = box b := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, hbox⟩
    · exact ⟨v, u, h, hbox.symm⟩
  let q : ℕ := b.val - a.val
  refine ⟨q, ?_⟩
  rw [OMA.S_mo_103383.denominators, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : a.val < b.val := hab
    omega
  · have : b.val < N ^ d + 1 := b.isLt
    omega
  · intro i
    have hval : (box a i).val = (box b i).val := congrArg (fun f => (f i).val) hab_box
    have hya0 : 0 ≤ Int.fract ((a.val : ℝ) * x i) * (N : ℝ) :=
      mul_nonneg (Int.fract_nonneg _) hN_pos.le
    have hyb0 : 0 ≤ Int.fract ((b.val : ℝ) * x i) * (N : ℝ) :=
      mul_nonneg (Int.fract_nonneg _) hN_pos.le
    have hfla0 : 0 ≤ ⌊Int.fract ((a.val : ℝ) * x i) * (N : ℝ)⌋ :=
      Int.floor_nonneg.mpr hya0
    have hflb0 : 0 ≤ ⌊Int.fract ((b.val : ℝ) * x i) * (N : ℝ)⌋ :=
      Int.floor_nonneg.mpr hyb0
    have hfl_eq :
        ⌊Int.fract ((a.val : ℝ) * x i) * (N : ℝ)⌋ =
          ⌊Int.fract ((b.val : ℝ) * x i) * (N : ℝ)⌋ := by
      have h1 : (Int.toNat ⌊Int.fract ((a.val : ℝ) * x i) * (N : ℝ)⌋ : ℤ) =
          ⌊Int.fract ((a.val : ℝ) * x i) * (N : ℝ)⌋ := Int.toNat_of_nonneg hfla0
      have h2 : (Int.toNat ⌊Int.fract ((b.val : ℝ) * x i) * (N : ℝ)⌋ : ℤ) =
          ⌊Int.fract ((b.val : ℝ) * x i) * (N : ℝ)⌋ := Int.toNat_of_nonneg hflb0
      have hval' : Int.toNat ⌊Int.fract ((a.val : ℝ) * x i) * (N : ℝ)⌋ =
          Int.toNat ⌊Int.fract ((b.val : ℝ) * x i) * (N : ℝ)⌋ := hval
      omega
    set m : ℤ := ⌊Int.fract ((a.val : ℝ) * x i) * (N : ℝ)⌋
    have ha_ge : (m : ℝ) ≤ Int.fract ((a.val : ℝ) * x i) * (N : ℝ) := Int.floor_le _
    have ha_lt : Int.fract ((a.val : ℝ) * x i) * (N : ℝ) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hb_ge : (m : ℝ) ≤ Int.fract ((b.val : ℝ) * x i) * (N : ℝ) := by
      rw [hfl_eq]
      exact Int.floor_le _
    have hb_lt : Int.fract ((b.val : ℝ) * x i) * (N : ℝ) < (m : ℝ) + 1 := by
      rw [hfl_eq]
      exact Int.lt_floor_add_one _
    have hdiff_mul :
        |Int.fract ((b.val : ℝ) * x i) * (N : ℝ) - Int.fract ((a.val : ℝ) * x i) * (N : ℝ)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff :
        |Int.fract ((b.val : ℝ) * x i) - Int.fract ((a.val : ℝ) * x i)| < 1 / (N : ℝ) := by
      rw [lt_div_iff₀ hN_pos]
      have hmul :
          |Int.fract ((b.val : ℝ) * x i) - Int.fract ((a.val : ℝ) * x i)| * (N : ℝ) =
            |Int.fract ((b.val : ℝ) * x i) * (N : ℝ) - Int.fract ((a.val : ℝ) * x i) * (N : ℝ)| := by
        rw [← sub_mul, abs_mul, abs_of_pos hN_pos]
      linarith
    let K : ℤ := ⌊(b.val : ℝ) * x i⌋ - ⌊(a.val : ℝ) * x i⌋
    have hq_cast : (q : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
      exact Nat.cast_sub (Nat.le_of_lt hab)
    have hfa := Int.floor_add_fract ((a.val : ℝ) * x i)
    have hfb := Int.floor_add_fract ((b.val : ℝ) * x i)
    have hK_eq :
        (q : ℝ) * x i - (K : ℝ) =
          Int.fract ((b.val : ℝ) * x i) - Int.fract ((a.val : ℝ) * x i) := by
      have hK_cast : (K : ℝ) = (⌊(b.val : ℝ) * x i⌋ : ℝ) - (⌊(a.val : ℝ) * x i⌋ : ℝ) := by
        simp [K]
      rw [hq_cast, hK_cast, sub_mul]
      linarith
    calc
      |(q : ℝ) * x i - (round ((q : ℝ) * x i) : ℝ)|
        ≤ |(q : ℝ) * x i - (K : ℝ)| := abs_sub_round_le_abs_sub_int _ K
      _ = |Int.fract ((b.val : ℝ) * x i) - Int.fract ((a.val : ℝ) * x i)| := by rw [hK_eq]
      _ < 1 / (N : ℝ) := hdiff
