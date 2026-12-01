/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.DerivativeBinomialBlocks
import Mathlib.Tactic

/- Exact recentering remainders of the four source phase monomials.
The first possible nonlinear degrees are q, 3h, h and 3h. -/
namespace Ree
set_option autoImplicit false
variable {K : Type*} [CommRing K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem add_pow_three_h (n : ℕ) (w d : K) :
    (w + d) ^ (3 * h n) = w ^ (3 * h n) + d ^ (3 * h n) := by
  have he : 3 * h n = 3 ^ (n + 1) := by rw [h, pow_succ]; ring
  rw [he, add_pow_char_pow]

theorem phase_D_shift_remainder (n : ℕ) (w d : K) :
    (w + d) ^ D n - w ^ (D n - 1) * (w + d) =
      (w + d) * ((w ^ q n + d ^ q n) ^ (q n - 1) - (w ^ q n) ^ (q n - 1)) := by
  have hf : (w + d) ^ q n = w ^ q n + d ^ q n := by
    simp only [q, add_pow_char_pow]
  rw [D_sub_one, Nat.add_sub_cancel, pow_succ', pow_mul, hf, pow_mul]
  ring

theorem phase_m_shift_remainder (n : ℕ) (w d : K) :
    (w + d) ^ m n - w ^ (m n - 2) * (w + d) ^ 2 =
      (w + d) ^ 2 * ((w ^ (3 * h n) + d ^ (3 * h n)) ^ (q n - h n - 1) -
        (w ^ (3 * h n)) ^ (q n - h n - 1)) := by
  rw [m_cubic_block_exponent, Nat.add_sub_cancel, pow_add, pow_mul, add_pow_three_h, pow_mul]
  ring

theorem phase_l_shift_remainder (n : ℕ) (w d : K) :
    (w + d) ^ l n - w ^ (l n - 1) * (w + d) =
      (w + d) * ((w ^ h n + d ^ h n) ^ (2 * q n - 3 * h n - 1) -
        (w ^ h n) ^ (2 * q n - 3 * h n - 1)) := by
  have hf : (w + d) ^ h n = w ^ h n + d ^ h n := by
    simp only [h, add_pow_char_pow]
  rw [l_sub_one, Nat.add_sub_cancel, pow_succ', pow_mul, hf, pow_mul]
  ring

theorem phase_e_shift_remainder (n : ℕ) (w d : K) :
    (w + d) ^ e n - w ^ (e n - 1) * (w + d) =
      (w + d) * ((w ^ (3 * h n) + d ^ (3 * h n)) ^ (h n - 1) -
        (w ^ (3 * h n)) ^ (h n - 1)) := by
  rw [e_eq_three_h_mul, Nat.add_sub_cancel, pow_succ', pow_mul, add_pow_three_h, pow_mul]
  ring

end Ree
