/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuadricCount
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public noncomputable section

/-! # Counts for a binary difference of squares and its hyperbolic extension -/

namespace Ree

open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

theorem sum_sq_sub_zero (hF : ringChar F ≠ 2) (d : F) :
    (∑ c : F, if c^2-d = 0 then (1 : ℤ) else 0) = quadraticChar F d+1 := by
  simpa only [sub_eq_zero, Finset.sum_boole, Set.toFinset_setOf] using quadraticChar_card_sqrts hF d

theorem finiteZeroCount_binary (hF : ringChar F ≠ 2) (d : F) :
    finiteZeroCount (fun p : F × F => p.2^2-d*p.1^2) =
      (Fintype.card F : ℤ)+((Fintype.card F : ℤ)-1)*quadraticChar F d := by
  simp only [finiteZeroCount, Fintype.sum_prod_type, sum_sq_sub_zero hF]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, MulChar.map_zero, zero_add]
  have hs : (∑ a ∈ Finset.univ.erase (0 : F), (quadraticChar F (d*a^2)+1)) =
      ((Fintype.card F : ℤ)-1)*(quadraticChar F d+1) := by
    calc
      _ = ∑ _a ∈ Finset.univ.erase (0 : F), (quadraticChar F d+1) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [map_mul, quadraticChar_sq_one' (Finset.mem_erase.mp ha).1, mul_one]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hs]
  ring

theorem finiteZeroCount_quaternary (hF : ringChar F ≠ 2) (d : F) :
    finiteZeroCount (fun p : (F × F) × F × F => p.2.1*p.2.2+(p.1.2^2-d*p.1.1^2)) =
      (Fintype.card F : ℤ)^3+(Fintype.card F : ℤ)*((Fintype.card F : ℤ)-1)*quadraticChar F d := by
  rw [finiteZeroCount_hyperbolic (fun p : F × F => p.2^2-d*p.1^2), finiteZeroCount_binary hF]
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

theorem finiteZeroCount_split_four :
    finiteZeroCount (fun p : (F × F) × F × F => p.2.1*p.2.2+p.1.1*p.1.2) =
      (Fintype.card F : ℤ)^3+(Fintype.card F : ℤ)*((Fintype.card F : ℤ)-1) := by
  rw [finiteZeroCount_hyperbolic (fun p : F × F => p.1*p.2)]
  have hh : finiteZeroCount (fun p : F × F => p.1*p.2) = 2*(Fintype.card F : ℤ)-1 := by
    have h0 := sum_mul_add_zero (0 : F)
    simpa only [finiteZeroCount, Fintype.sum_prod_type, add_zero,
      if_pos (rfl : (0 : F) = 0), ite_true, two_mul, sub_add_eq_add_sub] using h0
  rw [hh]
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

end Ree
