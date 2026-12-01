/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASPolynomial

/-! Change of variables for an infinity chart in the generic quadratic
field. With `z=1/u` and `w=v*z^(h+1)`, their equation is
`w²+w*z^(h+1)=z+z^(h+1)`.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

theorem inverse_power_cancel (x : K) (hx : x ≠ 0) (d r : ℕ) :
    x ^ d * (x⁻¹) ^ (d + r) = (x⁻¹) ^ r := by
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul]

theorem quadraticAS_infinity_change (m : ℕ) (u v : K) (hu : u ≠ 0)
    (hv : v ^ 2 + v = u ^ (m + 1) + u ^ (2 * m + 1)) :
    (v * (u⁻¹) ^ (m + 1)) ^ 2 + (v * (u⁻¹) ^ (m + 1)) * (u⁻¹) ^ (m + 1) =
      u⁻¹ + (u⁻¹) ^ (m + 1) := by
  calc
    _ = (v ^ 2 + v) * ((u⁻¹) ^ (m + 1)) ^ 2 := by ring
    _ = (u ^ (m + 1) + u ^ (2 * m + 1)) * (u⁻¹) ^ ((m + 1) * 2) := by rw [hv, ← pow_mul]
    _ = (u⁻¹) ^ (m + 1) + u⁻¹ := by
      rw [add_mul]
      congr 1
      · rw [show (m + 1) * 2 = (m + 1) + (m + 1) by omega, inverse_power_cancel u hu]
      · rw [show (m + 1) * 2 = (2 * m + 1) + 1 by omega, inverse_power_cancel u hu, pow_one]
    _ = _ := add_comm _ _

abbrev QuadraticASGeneric (K : Type*) [Field K] (n : ℕ) :=
  ASAlgebra (algebraMap K[X] (RatFunc K) (quadraticASPolynomial n))

attribute [local instance] quadraticASGenericField

noncomputable def quadraticASGenericU (n : ℕ) : QuadraticASGeneric K n :=
  algebraMap (RatFunc K) (QuadraticASGeneric K n) RatFunc.X

noncomputable def quadraticASGenericV (n : ℕ) : QuadraticASGeneric K n :=
  asGenerator (algebraMap K[X] (RatFunc K) (quadraticASPolynomial n))

theorem quadraticASGenericU_ne_zero (n : ℕ) : quadraticASGenericU (K := K) n ≠ 0 :=
  (map_ne_zero (algebraMap (RatFunc K) (QuadraticASGeneric K n))).mpr RatFunc.X_ne_zero

theorem quadraticASGeneric_equation (n : ℕ) :
    quadraticASGenericV (K := K) n ^ 2 + quadraticASGenericV n =
      quadraticASGenericU n ^ (h n + 1) + quadraticASGenericU n ^ (2 * h n + 1) := by
  have hp : algebraMap (RatFunc K) (QuadraticASGeneric K n)
      (algebraMap K[X] (RatFunc K) (quadraticASPolynomial n)) =
      quadraticASGenericU n ^ (h n + 1) + quadraticASGenericU n ^ (2 * h n + 1) := by
    change algebraMap (RatFunc K) (QuadraticASGeneric K n)
      (algebraMap K[X] (RatFunc K) (X ^ (h n + 1) + X ^ (2 * h n + 1))) = _
    rw [map_add, map_pow, map_pow, map_add, map_pow, map_pow]
    rfl
  exact (asGenerator_equation (algebraMap K[X] (RatFunc K) (quadraticASPolynomial n))).trans hp

noncomputable def quadraticASInfinityZ (n : ℕ) : QuadraticASGeneric K n :=
  (quadraticASGenericU n)⁻¹

noncomputable def quadraticASInfinityW (n : ℕ) : QuadraticASGeneric K n :=
  quadraticASGenericV n * quadraticASInfinityZ n ^ (h n + 1)

theorem quadraticASInfinity_equation (n : ℕ) :
    quadraticASInfinityW (K := K) n ^ 2 +
        quadraticASInfinityW n * quadraticASInfinityZ n ^ (h n + 1) =
      quadraticASInfinityZ n + quadraticASInfinityZ n ^ (h n + 1) :=
  quadraticAS_infinity_change (h n) (quadraticASGenericU n) (quadraticASGenericV n)
    (quadraticASGenericU_ne_zero n) (quadraticASGeneric_equation n)

end Suzuki
