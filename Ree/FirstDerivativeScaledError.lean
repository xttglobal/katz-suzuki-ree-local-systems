/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.FirstDerivativeNormalizedFormula
import Ree.DerivativeBinomialTailBounds
import Ladic.ScaledDerivativeErrorAlgebra
import Mathlib.Tactic

/- Source equation (6): the exact error decomposition and its valuation
assembly, in abstract coefficients before original-field instantiation. -/
noncomputable section
namespace Ree
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3]

def firstDerivativeScaledError (n : ℕ) (s zeta t : K) : K :=
  s ^ (q n + 2 * h n) * (1 - (1 + t ^ q n) ^ (q n - 1) - t ^ q n) +
    s ^ (2 * h n + 1) * ((1 + t) * ((1 + t ^ (3 * h n)) ^ (q n - h n - 1) - 1)) +
    zeta ^ (h n - 1) * (s ^ h n *
      ((1 + t ^ h n) ^ (2 * q n - 3 * h n - 1) - (1 - t ^ h n))) -
    zeta ^ (e n - 1) / s ^ h n * (1 + t ^ (3 * h n)) ^ (h n - 1)

theorem firstDerivativeScaledError_identity (n : ℕ) (s zeta r : K)
    (hs : s ≠ 0) (hr : r ^ q n + r = -s) :
    s ^ (2 * h n) * (firstDerivativeNormalized n s zeta (r / s) -
      zeta ^ (h n - 1) / s ^ h n * (1 - (r / s) ^ h n)) =
    firstDerivativeScaledError n s zeta (r / s) := by
  have hc : s ^ q n * (r / s) ^ q n + s * (1 + r / s) = 0 := by
    have hx : s ^ q n * (r / s) ^ q n = r ^ q n := by
      rw [← mul_pow]
      field_simp [hs]
    have ht : s * (1 + r / s) = s + r := by field_simp [hs]
    rw [hx, ht]
    linear_combination hr
  have h2 : s ^ (2 * h n) = (s ^ h n) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm (h n) 2]
  have h3 : s ^ (3 * h n) = (s ^ h n) ^ 3 := by
    rw [← pow_mul, Nat.mul_comm (h n) 3]
  have hQ : s ^ (q n + 2 * h n) = (s ^ h n) ^ 2 * s ^ q n := by
    rw [pow_add, h2]
    ring
  have hm : s ^ (2 * h n + 1) = (s ^ h n) ^ 2 * s := by rw [pow_succ, h2]
  dsimp only [firstDerivativeNormalized, firstDerivativeScaledError]
  rw [h2, h3, hQ, hm]
  simpa only [mul_assoc] using
    Ladic.scaledDerivativeErrorAlgebra s (s ^ h n) (s ^ q n) (r / s) ((r / s) ^ q n)
      ((r / s) ^ h n) ((1 + (r / s) ^ (3 * h n)) ^ (h n - 1))
      ((1 + (r / s) ^ q n) ^ (q n - 1))
      ((1 + (r / s) ^ (3 * h n)) ^ (q n - h n - 1))
      ((1 + (r / s) ^ h n) ^ (2 * q n - 3 * h n - 1))
      (zeta ^ (h n - 1)) (zeta ^ (e n - 1)) (pow_ne_zero _ hs) hc

variable [LinearOrderedCommGroupWithZero G]

theorem firstDerivativeScaledError_small (v : Valuation K G) (n : ℕ) (s zeta t : K)
    (hs : 1 < v s) (hz : v zeta = 1) (ht : v t ≤ 1)
    (hD : v (s ^ (q n + 2 * h n) *
      (1 - (1 + t ^ q n) ^ (q n - 1) - t ^ q n)) < 1)
    (hm : v (s ^ (2 * h n + 1) *
      ((1 + t) * ((1 + t ^ (3 * h n)) ^ (q n - h n - 1) - 1))) < 1)
    (hl : v (s ^ h n *
      ((1 + t ^ h n) ^ (2 * q n - 3 * h n - 1) - (1 - t ^ h n))) < 1) :
    v (firstDerivativeScaledError n s zeta t) < 1 := by
  have hzu (d : ℕ) (x : K) : v (zeta ^ d * x) = v x := by
    rw [map_mul, map_pow, hz, one_pow, one_mul]
  have he : v (zeta ^ (e n - 1) / s ^ h n *
      (1 + t ^ (3 * h n)) ^ (h n - 1)) < 1 := by
    rw [map_mul, map_div₀, map_pow, map_pow, hz, one_pow]
    apply lt_of_le_of_lt (mul_le_mul_left' (derivative_e_block_integral v n t ht) _)
    rw [mul_one]
    exact (div_lt_one₀ (pow_pos (zero_lt_one.trans hs) _)).mpr
      (one_lt_pow₀ hs (h_pos n).ne')
  dsimp only [firstDerivativeScaledError]
  apply v.map_sub_lt
  · apply v.map_add_lt
    · exact v.map_add_lt hD hm
    · rwa [hzu]
  · exact he

end Ree
