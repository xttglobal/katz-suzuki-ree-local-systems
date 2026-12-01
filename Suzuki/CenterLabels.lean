/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.TracePolynomial

/-! The kernel of the translation on an exact-center cluster. This module
proves the finite-field calculation used after Hensel lifting.
-/

namespace Suzuki

theorem field_pow_h_sq_fixed_iff (n : ℕ) (x : SuzukiField n) :
    x ^ (h n ^ 2) = x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro hx
    have hs := congrArg (fun z : SuzukiField n => z ^ 2) hx
    rw [← pow_mul, Nat.mul_comm (h n ^ 2) 2, ← q_eq, field_pow_q] at hs
    have hp : x * (x - 1) = 0 := by
      calc
        x * (x - 1) = x ^ 2 - x := by ring
        _ = 0 := sub_eq_zero.mpr hs.symm
    rcases mul_eq_zero.mp hp with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr (sub_eq_zero.mp hone)
  · rintro (rfl | rfl)
    · exact zero_pow (by have := h_pos n; positivity)
    · exact one_pow _

noncomputable def clusterShift (n : ℕ) (c r : SuzukiField n) : SuzukiField n :=
  (c * r) ^ (h n ^ 2) + c * r

theorem clusterShift_zero_iff (n : ℕ) (c r : SuzukiField n) (hc : c ≠ 0) :
    clusterShift n c r = 0 ↔ r = 0 ∨ r = c⁻¹ := by
  rw [clusterShift, CharTwo.add_eq_zero, field_pow_h_sq_fixed_iff]
  rw [mul_comm c r]
  simp only [mul_eq_zero, hc, or_false, mul_eq_one_iff_eq_inv₀ hc]

theorem clusterShift_add (n : ℕ) (c r t : SuzukiField n) :
    clusterShift n c (r + t) = clusterShift n c r + clusterShift n c t := by
  have he : h n ^ 2 = 2 ^ (2 * n) := by simp [h, pow_mul, Nat.mul_comm]
  simp only [clusterShift, mul_add, he, add_pow_char_pow]
  ring

theorem clusterShift_kernel_card (n : ℕ) (c : SuzukiField n) (hc : c ≠ 0) :
    Nat.card {r : SuzukiField n // clusterShift n c r = 0} = 2 := by
  classical
  have hs : {r : SuzukiField n | clusterShift n c r = 0} = {0, c⁻¹} := by
    ext r
    exact clusterShift_zero_iff n c r hc
  change Nat.card ↥{r : SuzukiField n | clusterShift n c r = 0} = 2
  rw [hs, Nat.card_eq_fintype_card]
  simp [(inv_ne_zero hc).symm]

/-- The power `e` permutes the nonzero residues: `h+1` is an explicit inverse. -/
theorem residue_power_inverse (n : ℕ) (x : SuzukiField n) (hx : x ≠ 0) :
    (x ^ e n) ^ (h n + 1) = x := by
  letI := Fintype.ofFinite (SuzukiField n)
  have hc : Fintype.card (SuzukiField n) = q n := by
    rw [Fintype.card_eq_nat_card, field_card]
  have hp : x ^ (q n - 1) = 1 := by
    rw [← hc]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  rw [← pow_mul, scalar_exponent_inverse, pow_add, Nat.mul_comm (h n), pow_mul, hp]
  simp

theorem residue_power_twice_h (n : ℕ) (x : SuzukiField n) (hx : x ≠ 0) :
    (x ^ e n) ^ (2 * h n + 1) = x ^ (2 * h n) := by
  letI := Fintype.ofFinite (SuzukiField n)
  have hc : Fintype.card (SuzukiField n) = q n := by
    rw [Fintype.card_eq_nat_card, field_card]
  have hp : x ^ (q n - 1) = 1 := by
    rw [← hc]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  rw [← pow_mul, scalar_exponent_twice_h, pow_add,
    Nat.mul_comm (2 * h n - 1), pow_mul, hp]
  simp

end Suzuki
