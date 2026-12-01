/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.NormCharacterSum
public import Ree.QuadraticCharacterSum

@[expose] public noncomputable section

/-! # The zero slice and the remaining two-variable norm sum

The first-coordinate-zero slice is evaluated unconditionally. The desired
Hecke parameter is reduced, in both directions, to one explicit identity.
-/

namespace Ree

open scoped BigOperators Classical

variable (n : ℕ) [Fintype (ReeField n)]

theorem reeNorm_sum_zero_zero :
    (∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n 0 0 c)) = (q n : ℤ)-1 := by
  have hn (c : ReeField n) : reeNorm n 0 0 c = c^2 := by simp [reeNorm]
  simp_rw [hn]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ReeField n))]
  simp only [zero_pow (by decide : 2 ≠ 0), MulChar.map_zero, zero_add]
  calc
    _ = ∑ _c ∈ Finset.univ.erase (0 : ReeField n), (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact quadraticChar_sq_one' (Finset.mem_erase.mp hc).1
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos,
        Nat.cast_one, ← Nat.card_eq_fintype_card, reeField_card]

theorem reeNorm_sum_zero_nonzero (b : ReeField n) (hb : b ≠ 0) :
    (∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n 0 b c)) = -1 := by
  have hn (c : ReeField n) : reeNorm n 0 b c = c^2+b*reeTitsTheta n b := by
    simp [reeNorm, add_comm]
  simp_rw [hn]
  exact quadraticChar_sum_sq_add
    (by rw [ringChar.eq (ReeField n) 3]; norm_num) _
    (mul_ne_zero hb ((map_ne_zero (reeTitsTheta n)).mpr hb))

theorem reeNorm_sum_zero_first :
    (∑ b : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n 0 b c)) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ReeField n)), reeNorm_sum_zero_zero]
  have hs : (∑ b ∈ Finset.univ.erase (0 : ReeField n), ∑ c : ReeField n,
      quadraticChar (ReeField n) (reeNorm n 0 b c)) = -((q n : ℤ)-1) := by
    calc
      _ = ∑ _b ∈ Finset.univ.erase (0 : ReeField n), (-1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact reeNorm_sum_zero_nonzero n b (Finset.mem_erase.mp hb).1
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
          ← Nat.card_eq_fintype_card, reeField_card]
        ring
  rw [hs, add_neg_cancel]

theorem quadraticHeckeParameter_eq_one_slice :
    quadraticHeckeParameter n = ((q n : ℤ)-1) *
      ∑ b : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n 1 b c) := by
  rw [quadraticHeckeParameter_eq_norm_slices, reeNorm_sum_zero_first, zero_add]

theorem quadraticHeckeParameter_eq_shifted_sum :
    quadraticHeckeParameter n = ((q n : ℤ)-1) *
      ∑ d : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n)
        (d*reeTitsTheta n d-d^2+c^2-reeTitsTheta n c-1) := by
  rw [quadraticHeckeParameter_eq_one_slice]
  congr 1
  have hh := _root_.Equiv.sum_comp (Equiv.subRight (1 : ReeField n))
    (fun b => ∑ c : ReeField n, quadraticChar (ReeField n) (reeNorm n 1 b c))
  rw [← hh]
  simp only [Equiv.subRight_apply, reeNorm_one_shift]

theorem quadraticHeckeParameter_value_iff :
    quadraticHeckeParameter n = (q n : ℤ)-(q n : ℤ)^2 ↔
      (∑ d : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n)
        (d*reeTitsTheta n d-d^2+c^2-reeTitsTheta n c-1)) = -(q n : ℤ) := by
  rw [quadraticHeckeParameter_eq_shifted_sum]
  have hq : (q n : ℤ)-1 ≠ 0 := by
    have hq' := q_gt_one n
    omega
  rw [show (q n : ℤ)-(q n : ℤ)^2 = ((q n : ℤ)-1)*(-(q n : ℤ)) by ring]
  exact ⟨mul_left_cancel₀ hq, congrArg (((q n : ℤ)-1) * ·)⟩

omit [Fintype (ReeField n)] in
theorem reeNorm_shifted_ne_zero (d c : ReeField n) :
    d*reeTitsTheta n d-d^2+c^2-reeTitsTheta n c-1 ≠ 0 := by
  rw [← reeNorm_one_shift]
  intro hh
  exact one_ne_zero ((reeNorm_eq_zero_iff n 1 (d-1) c).mp hh).1

end Ree
