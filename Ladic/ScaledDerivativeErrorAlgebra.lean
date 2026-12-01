/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

/- The exact scaled derivative error algebra. The sole relation is the
original Lang cancellation. -/
namespace Ladic
set_option autoImplicit false
variable {K : Type*} [Field K]

theorem scaledDerivativeErrorAlgebra (s H Q t x u y B C E beta gamma : K)
    (hH : H ≠ 0) (hc : Q * x + s * (1 + t) = 0) :
    H ^ 2 * (Q * (1 - B) + s * (1 + t) * C + beta / H * E - gamma / H ^ 3 * y -
      beta / H * (1 - u)) =
    H ^ 2 * Q * (1 - B - x) + H ^ 2 * s * ((1 + t) * (C - 1)) +
      beta * H * (E - (1 - u)) - gamma / H * y := by
  field_simp [hH]
  linear_combination H ^ 3 * hc

end Ladic
