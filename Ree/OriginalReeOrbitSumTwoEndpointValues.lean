/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalFiniteReeOrbitSumValuation

/-! Exact valuation degrees at the two original rational-base endpoints.
These field equalities are the numerical input for rational quotient
generation. -/
noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange
set_option autoImplicit false

theorem originalReeOrbitSum_uniformizer_value (n : ℕ) :
    valuation n (originalReeOrbitSum n) =
      (valuation n (uniformizer n))⁻¹ ^ (q n ^ 3 * (q n - 1)) := by
  rw [originalReeOrbitSum_value]
  change LaurentTower.valuation n (LaurentTower.pole n) ^ (q n - 1) =
    (LaurentTower.valuation n (LaurentTower.uniformizer n))⁻¹ ^ (q n ^ 3 * (q n - 1))
  rw [(LaurentTower.pole_value n).2, LaurentTower.uniformizer_value, inv_inv]
  exact (LaurentTower.fullPole_value_power n).symm

theorem originalTameOrbitTerm_weyl_value (n : ℕ) :
    valuation n (fieldInvolution n (originalTameOrbitTerm n)) =
      valuation n (uniformizer n) ^ (q n - 1) := by
  have hp : fieldInvolution n (pole n) = invertedPole n := by
    simp only [pole, lang, map_sub, map_pow, fieldInvolution_R,
      invertedPole, invertedCoordinates_R]
  change valuation n (fieldInvolution n (pole n ^ (q n - 1))) = _
  rw [map_pow, hp, map_pow, invertedPole_value]

theorem originalReeOrbitSum_weyl_endpoint_degree (n : ℕ) :
    valuation n (originalReeOrbitSum n) *
      valuation n (fieldInvolution n (originalTameOrbitTerm n)) ^ (q n ^ 3) = 1 := by
  rw [originalReeOrbitSum_uniformizer_value, originalTameOrbitTerm_weyl_value,
    ← pow_mul, Nat.mul_comm (q n - 1) (q n ^ 3), inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero _ ((map_ne_zero (valuation n)).mpr (uniformizer_ne_zero n)))

end Ree.RationalEquationField
