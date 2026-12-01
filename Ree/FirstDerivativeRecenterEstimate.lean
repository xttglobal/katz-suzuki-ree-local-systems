/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.FirstDerivativeScaledError
import Mathlib.Tactic

/- Source equation (6) for the derivative. The modules that use it prove
every coordinate and weighted remainder bound. -/
namespace Ree
set_option autoImplicit false
open Polynomial
variable {K G : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero G]

theorem firstDerivativeRecenter_estimate (v : Valuation K G) {n : ℕ} (hn : 1 ≤ n)
    (s zeta r : K) (hs : s ≠ 0) (hsval : 1 < v s)
    (hz : zeta ^ (q n - 1) = -1) (hzval : v zeta = 1)
    (hr : r ^ q n + r = -s) (ht : v (r / s) ≤ 1)
    (hD : v (s ^ (q n + 2 * h n) *
      (1 - (1 + (r / s) ^ q n) ^ (q n - 1) - (r / s) ^ q n)) < 1)
    (hm : v (s ^ (2 * h n + 1) *
      ((1 + r / s) * ((1 + (r / s) ^ (3 * h n)) ^ (q n - h n - 1) - 1))) < 1)
    (hl : v (s ^ h n *
      ((1 + (r / s) ^ h n) ^ (2 * q n - 3 * h n - 1) - (1 - (r / s) ^ h n))) < 1) :
    v (s ^ (2 * h n) *
      ((descentPhase n s).derivative.eval (zeta * (1 + r / s)) / s ^ (3 * h n + 1) -
        zeta ^ (h n - 1) / s ^ h n * (1 - (r / s) ^ h n))) < 1 := by
  rw [firstDerivativeNormalized_formula hn s zeta (r / s) hs hz,
    firstDerivativeScaledError_identity n s zeta r hs hr]
  exact firstDerivativeScaledError_small v n s zeta (r / s) hsval hzval ht hD hm hl

end Ree
