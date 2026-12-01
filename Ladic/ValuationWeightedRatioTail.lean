/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

/- Convert a binomial tail bound into a strictly integral weighted
Laurent error, retaining the intrinsic ordered value group. -/
noncomputable section
namespace Ladic
set_option autoImplicit false
variable {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

theorem weighted_ratio_pow_lt_one (rho : G) (hrho : 1 < rho)
    (q d k : ℕ) (hk : q * d + k < q * k) :
    (rho ^ q) ^ d * (rho / rho ^ q) ^ k < 1 := by
  rw [div_pow, ← mul_div_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  exact (div_lt_one₀ (pow_pos (zero_lt_one.trans hrho) _)).mpr
    (pow_lt_pow_right₀ hrho hk)

theorem valuation_weighted_ratio_tail_lt_one (v : Valuation K G)
    (s t error : K) (rho : G) (q d k : ℕ) (hrho : 1 < rho)
    (hs : v s = rho ^ q) (ht : v t = rho / rho ^ q)
    (he : v error ≤ v t ^ k) (hk : q * d + k < q * k) :
    v (s ^ d * error) < 1 := by
  rw [map_mul, map_pow, hs]
  apply lt_of_le_of_lt (mul_le_mul_left' he _)
  rw [ht]
  exact weighted_ratio_pow_lt_one rho hrho q d k hk

end Ladic
