/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination

/-! A first-order Taylor computation in a ring of characteristic two with a
square-zero element. It says that the defect of the infinity-chart equation on
a square-zero thickening is killed by the perturbation given by the Bézout
coefficients of the Jacobian ideal.
-/

namespace Suzuki

theorem add_pow_two_pow_of_two_eq_zero {Q : Type*} [CommRing Q] (h2 : (2 : Q) = 0)
    (x y : Q) : ∀ k : ℕ, (x + y) ^ 2 ^ k = x ^ 2 ^ k + y ^ 2 ^ k
  | 0 => by simp
  | (k + 1) => by
      have hk := add_pow_two_pow_of_two_eq_zero h2 x y k
      have hsq : ∀ a b : Q, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
        linear_combination (a * b) * h2
      rw [pow_succ, pow_mul, hk, hsq, pow_mul, pow_mul]

variable {Q : Type*} [CommRing Q]

theorem square_zero_lift_identity (m : ℕ) (Φ ζ ω : Q) (h2 : (2 : Q) = 0) (hΦ : Φ ^ 2 = 0)
    (hfrob : (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) ^ (m + 1) = ζ ^ (m + 1))
    (hrel : ω ^ 2 + ζ ^ (m + 2) * ω - (ζ + ζ ^ (m + 2)) = Φ) :
    (ω + ζ ^ m * (ω + 1) ^ 2 * Φ) ^ 2 +
        (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) ^ (m + 2) *
          (ω + ζ ^ m * (ω + 1) ^ 2 * Φ) -
        ((ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) +
          (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) ^ (m + 2)) = 0 := by
  have hA : (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) ^ (m + 2) =
      ζ ^ (m + 1) * (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ, hfrob]
  rw [hA]
  linear_combination hrel
    + (Φ * (1 + ζ ^ (m + 1) * ζ ^ (m + 1) * (ω + 1) ^ 2 + ω * (ζ ^ m * (ω + 1) ^ 2)
        + ζ ^ (m + 1) * (ω + 1)
        - (ζ ^ (m + 1) * (ω + 1) + 1) * (1 + ζ ^ (m + 1)))) * h2
    + ((ζ ^ m * (ω + 1) ^ 2) ^ 2
        + ζ ^ (m + 1) * (ζ ^ (m + 1) * (ω + 1) + 1) * (ζ ^ m * (ω + 1) ^ 2)) * hΦ

end Suzuki
