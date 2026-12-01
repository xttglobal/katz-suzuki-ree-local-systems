/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationInversePowerTail

namespace Ladic
variable {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

theorem valuation_bounded_inverse_power_tail_lt_one (v : Valuation K G) (s delta error : K)
    (B d k : ℕ) (hs : 1 < v s) (hd : v delta ≤ 1 / v s ^ B)
    (he : v error ≤ v delta ^ k) (hk : d < B * k) : v (s ^ d * error) < 1 := by
  rw [v.map_mul, v.map_pow]
  apply lt_of_le_of_lt (mul_le_mul_left' (he.trans (pow_le_pow_left₀ zero_le hd k)) _)
  rw [div_pow, one_pow, ← pow_mul, mul_one_div]
  exact (div_lt_one₀ (pow_pos (zero_lt_one.trans hs) _)).mpr
    (pow_lt_pow_right₀ hs hk)

end Ladic
