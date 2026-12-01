/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationBinomialRemainder
import Mathlib.Tactic

/- Uniform power differences around a valued unit. This supplies the
nonlinear Frobenius-block bounds for the recentering shift. -/
namespace Ladic
set_option autoImplicit false
variable {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

theorem valuation_unit_power_increment_le (v : Valuation K G) (N : ℕ) (w d : K)
    (hw : v w = 1) (hd : v d ≤ 1) : v ((w + d) ^ N - w ^ N) ≤ v d := by
  have hw0 : w ≠ 0 := by
    intro he
    rw [he, map_zero] at hw
    exact zero_ne_one hw
  have he : (w + d) ^ N - w ^ N = w ^ N * ((1 + d / w) ^ N - 1) := by
    have ht : w * (1 + d / w) = w + d := by field_simp [hw0]
    rw [← ht, mul_pow]
    ring
  have ht : v (d / w) = v d := by rw [map_div₀, hw, div_one]
  have hb := valuation_one_add_pow_sub_one_le v N (d / w) (by rwa [ht])
  rw [ht] at hb
  rw [he, map_mul, map_pow, hw, one_pow, one_mul]
  exact hb

end Ladic
