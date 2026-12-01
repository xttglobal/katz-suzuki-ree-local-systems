/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitBranchCompletedReciprocalCoordinate
import Ree.OriginalOrbitTameResidueArithmetic
import Ladic.RationalFunctionSemilinearEvaluation

/-! The same branch-zero quotient coordinate intertwines the original
equation q-Frobenius with coefficient-only rational q-Frobenius. This is
the field input for a proper-cover arithmetic square. -/
noncomputable section
namespace Ree.RationalEquationField
open Polynomial
set_option autoImplicit false

def originalOrbitNormalizedFieldEmbedding {n : ℕ} (hn : 1 ≤ n) :
    Base n →+* embeddedField n :=
  (reeQuotientFieldEmbedding n).toRingHom.comp (originalOrbitBranchNormalizedBaseHom hn)

theorem originalOrbitNormalizedFieldEmbedding_constant {n : ℕ} (hn : 1 ≤ n)
    (c : LaurentTower.Constants n) :
    originalOrbitNormalizedFieldEmbedding hn (algebraMap (LaurentTower.Constants n) (Base n) c) =
      algebraMap (LaurentTower.Constants n) (embeddedField n) c := by
  change reeQuotientFieldEmbedding n
    (originalReeOrbitSumCoordinateChange n
      (baseCoordinateTranslation n (-originalOrbitTameValue hn)
        (algebraMap (LaurentTower.Constants n) (Base n) c))) = _
  rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgHom.commutes]

theorem originalOrbitNormalizedFieldEmbedding_X {n : ℕ} (hn : 1 ≤ n) :
    originalOrbitNormalizedFieldEmbedding hn RatFunc.X = originalReeOrbitSum n -
      algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn) :=
  originalOrbitBranchNormalizedBaseHom_X hn

private theorem rationalCoefficientMap_eq_baseAut (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) (z : Base n) :
    Ladic.rationalCoefficientMap a.toRingHom z = originalEquationCoefficientBaseAut n a z := by
  induction z using RatFunc.induction_on with
  | f p q hq =>
      rw [Ladic.rationalCoefficientMap_fraction, map_div₀]
      have hp (p : PolynomialBase n) :
          originalEquationCoefficientBaseAut n a (algebraMap (PolynomialBase n) (Base n) p) =
            algebraMap (PolynomialBase n) (Base n) (p.map a.toRingHom) := by
        exact IsFractionRing.ringEquivOfRingEquiv_algebraMap
          (K := Base n) (L := Base n) (Polynomial.mapEquiv a) p
      rw [hp, hp]

theorem originalOrbitNormalizedFieldEmbedding_qFrobenius {n : ℕ} (hn : 1 ≤ n)
    (z : Base n) :
    originalEquationQFrobenius n (originalOrbitNormalizedFieldEmbedding hn z) =
      originalOrbitNormalizedFieldEmbedding hn
        (originalEquationCoefficientBaseAut n (originalEquationQFrobeniusConstants n) z) := by
  have hc (c : LaurentTower.Constants n) :
      originalEquationQFrobenius n (originalOrbitNormalizedFieldEmbedding hn
        (algebraMap (PolynomialBase n) (Base n) (C c))) =
      originalOrbitNormalizedFieldEmbedding hn (algebraMap (PolynomialBase n) (Base n)
        (C (originalEquationQFrobeniusConstants n c))) := by
    simp only [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
      originalOrbitNormalizedFieldEmbedding_constant]
    exact originalEquationConstantSemilinear_constant n (originalEquationQFrobeniusConstants n) c
  have hX : originalEquationQFrobenius n (originalOrbitNormalizedFieldEmbedding hn
      (algebraMap (PolynomialBase n) (Base n) X)) =
      originalOrbitNormalizedFieldEmbedding hn (algebraMap (PolynomialBase n) (Base n) X) := by
    have hβ : originalEquationQFrobenius n
        (algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn)) =
        algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn) := by
      change originalEquationConstantSemilinear n (originalEquationQFrobeniusConstants n)
        (algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn)) = _
      rw [originalEquationConstantSemilinear_constant, originalOrbitTameResidue_qFrobenius_fixed hn]
    rw [RatFunc.algebraMap_X, originalOrbitNormalizedFieldEmbedding_X, map_sub,
      originalFiniteEquationField_qFrobenius_fixed n _ (originalReeOrbitSum_mem_finite n), hβ]
  have he := Ladic.rationalEvaluation_semilinear (originalEquationQFrobeniusConstants n)
    (originalEquationQFrobenius n) (originalOrbitNormalizedFieldEmbedding hn) hc hX z
  rw [rationalCoefficientMap_eq_baseAut] at he
  exact he

end Ree.RationalEquationField
