/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedDifferentExponent
public import Ree.GrossPermutationConductor

/-! The computed Borel different exponent has the numerical transitivity
relation with the marked permutation Artin sum. Identifying the latter
with an intermediate cover's different still requires the local
geometric comparison; that identification is. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

theorem markedDifferentExponent_permutation_relation (n : ℕ) :
    (markedDifferentExponent n : ℚ) =
      ((q n : ℚ)-2) + ((q n : ℚ)-1)*reeMarkedPermutationArtinSum n := by
  have hq : 1 ≤ q n := q_pos n
  have hq2 : 1 ≤ q n^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (q_pos n).ne')
  have hq3 : 1 ≤ q n^3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (q_pos n).ne')
  have hb : 1 ≤ q n^3*(q n-1) :=
    Nat.mul_pos (pow_pos (q_pos n) _) (Nat.sub_pos_of_lt (q_gt_one n))
  rw [reeMarkedPermutationArtinSum_eq]
  simp only [markedDifferentExponent, borelOrder, a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub hb, Nat.cast_sub hq3, Nat.cast_sub hq2, Nat.cast_sub hq,
    Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  ring

end Ree.RationalEquationField
