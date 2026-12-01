/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.RationalFinitePointValuation
import Ladic.ValuationExtensionConstruction
import Ree.OriginalReeOrbitSumValuativePoleExclusion

/-! The original full-Ree orbit sum is a Laurent polynomial in the original
rational parameter. Finite-point valuations extend to the original equation
field; its checked valuative bound excludes every nonzero pole. -/
noncomputable section
namespace Ree.RationalEquationField
open Polynomial
open scoped Classical WithZero
set_option autoImplicit false

def originalReeOrbitSumBase (n : ℕ) : Base n :=
  Classical.choose (reeInvariantField_mem_base n
    ⟨originalReeOrbitSum n, originalReeOrbitSum_mem_invariants n⟩)

theorem originalReeOrbitSumBase_coe (n : ℕ) :
    algebraMap (Base n) (embeddedField n) (originalReeOrbitSumBase n) =
      originalReeOrbitSum n :=
  Classical.choose_spec (reeInvariantField_mem_base n
    ⟨originalReeOrbitSum n, originalReeOrbitSum_mem_invariants n⟩)

theorem originalReeOrbitSumBase_finitePoint_bounded (n : ℕ)
    (a : LaurentTower.Constants n) (ha : a ≠ 0) :
    Ladic.rationalFinitePointValuation a (originalReeOrbitSumBase n) ≤ 1 := by
  let v := Ladic.rationalFinitePointValuation a
  let A := v.valuationSubring
  let W := Ladic.extensionValuation A (embeddedField n)
  have hback (z : Base n) :
      W (algebraMap (Base n) (embeddedField n) z) ≤ 1 ↔ v z ≤ 1 :=
    (Ladic.extensionValuation_base_le_one_iff A (embeddedField n) z).trans
      ((A.valuation_le_one_iff z).trans (v.mem_valuationSubring_iff z))
  have hequiv : v.IsEquiv (W.comap (algebraMap (Base n) (embeddedField n))) :=
    Valuation.isEquiv_iff_val_le_one.mpr (fun {z} => (hback z).symm)
  have hX : W (algebraMap (Base n) (embeddedField n) RatFunc.X) = 1 := by
    have h := (Valuation.IsEquiv.eq_iff hequiv).mp
      (show v RatFunc.X = v 1 by
        rw [map_one]
        exact Ladic.rationalFinitePointValuation_X a ha)
    simpa only [Valuation.comap_apply, map_one] using h
  have hT : W (originalTameOrbitTerm n) = 1 := by
    change W (pole n ^ (q n - 1)) = 1
    rw [quotient_equation]
    change W (algebraMap (Base n) (embeddedField n) RatFunc.X⁻¹) = 1
    rw [map_inv₀, map_inv₀, hX, inv_one]
  apply (hback (originalReeOrbitSumBase n)).mp
  rw [originalReeOrbitSumBase_coe]
  exact originalReeOrbitSum_valuation_le_one n W hT

theorem originalReeOrbitSumBase_is_Laurent (n : ℕ) :
    ∃ p : (LaurentTower.Constants n)[X], ∃ m : ℕ,
      originalReeOrbitSumBase n =
        algebraMap (LaurentTower.Constants n)[X] (Base n) p / RatFunc.X ^ m :=
  Ladic.rationalFunction_bounded_nonzero_points_is_Laurent
    (originalReeOrbitSumBase n) (originalReeOrbitSumBase_finitePoint_bounded n)

end Ree.RationalEquationField
