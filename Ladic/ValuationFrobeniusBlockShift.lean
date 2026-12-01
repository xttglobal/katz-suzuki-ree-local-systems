/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationUnitPowerIncrement
import Mathlib.Tactic

/- All nonlinear phase recentering blocks obey one uniform estimate. -/
namespace Ladic
set_option autoImplicit false
variable {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

theorem valuation_frobenius_block_shift_le (v : Valuation K G) (N k c : ℕ) (w d : K)
    (hw : v w = 1) (hd : v d ≤ 1) :
    v ((w + d) ^ c * ((w ^ k + d ^ k) ^ N - (w ^ k) ^ N)) ≤ v d ^ k := by
  have hb := valuation_unit_power_increment_le v N (w ^ k) (d ^ k)
    (by rw [map_pow, hw, one_pow]) (by rw [map_pow]; exact pow_le_one₀ zero_le hd)
  rw [v.map_pow] at hb
  rw [map_mul, map_pow]
  calc
    _ ≤ 1 * v d ^ k := mul_le_mul'
      (pow_le_one₀ zero_le (v.map_add_le (by rw [hw]) hd)) hb
    _ = _ := one_mul _

end Ladic
