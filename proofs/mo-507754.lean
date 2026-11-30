import OMAStatements.S_mo_507754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507754.main := by
  intro F _ G _
  have hcyc : IsCyclic G :=
    isCyclic_of_injective_ringHom ((Units.coeHom F).comp G.subtype)
      (Units.val_injective.comp Subtype.val_injective)
  obtain ⟨t, ht⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  rw [Nat.card_eq_fintype_card] at ht
  refine ⟨t, ht, fun i => ?_⟩
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    have hterm : ∀ g : G, (g.val.val : F) ^ (Fintype.card G * k) = 1 := by
      intro g
      have hg : g ^ (Fintype.card G * k) = 1 := by
        rw [pow_mul, pow_card_eq_one, one_pow]
      have hval : ((g ^ (Fintype.card G * k) : G).val.val : F) = 1 := by
        rw [hg]
        rfl
      simpa using hval
    calc
      ∑ g : G, (g.val.val : F) ^ (Fintype.card G * k)
          = ∑ _g : G, (1 : F) := Finset.sum_congr rfl fun g _ => hterm g
      _ = (Fintype.card G : F) := by simp
  · have hti : (t.val.val : F) ^ i ≠ 1 := by
      intro heq
      apply h
      rw [← ht, orderOf_dvd_iff_pow_eq_one]
      apply Subtype.ext
      apply Units.ext
      simpa using heq
    have hmul :
        (t.val.val : F) ^ i * ∑ g : G, (g.val.val : F) ^ i =
          ∑ g : G, (g.val.val : F) ^ i := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
      simp [mul_pow]
    have hzero : ((t.val.val : F) ^ i - 1) * ∑ g : G, (g.val.val : F) ^ i = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hti)
