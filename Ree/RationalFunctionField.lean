/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalRegular
public import Ladic.SchemeFunctionFieldChart

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

instance affineNormalization_fractionField (n : ℕ) :
    IsFractionRing (affineNormalization n) (embeddedField n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension (PolynomialBase n) (Base n)
    (embeddedField n) (affineNormalization n)

/-- The function field of the glued rational base, using its affine chart. -/
def baseFunctionFieldEquiv (n : ℕ) : (gluedBaseScheme n).functionField ≃+* Base n :=
  Ladic.functionFieldEquivOfAffineChart (R := .of (PolynomialBase n))
    (K := Base n) (X := gluedBaseScheme n) (affineBaseToGlued n)
    (hi := affineBaseToGlued_open n)

/-- The function field of the glued normalization, using its affine chart. -/
def equationFunctionFieldEquiv (n : ℕ) :
    (gluedScheme n).functionField ≃+* embeddedField n :=
  Ladic.functionFieldEquivOfAffineChart (R := .of (affineNormalization n))
    (K := embeddedField n) (X := gluedScheme n) (affineToGlued n)
    (hi := affineToGlued_open n)

/-- The proper integral model has the equation field. The equation-field
comparison does not prescribe root labels. -/
def independentFunctionFieldEquiv (n : ℕ) :
    (gluedScheme n).functionField ≃+*
      EquationTower.coordinateField (Base n) n (quotient n) :=
  (equationFunctionFieldEquiv n).trans (equationFieldEquiv n).symm.toRingEquiv

theorem baseFunctionFieldEquiv_germ (n : ℕ) (r : PolynomialBase n) :
    baseFunctionFieldEquiv n
      (Ladic.affineChartToFunctionField (R := .of (PolynomialBase n))
        (X := gluedBaseScheme n) (affineBaseToGlued n)
        (hi := affineBaseToGlued_open n) r) =
      algebraMap (PolynomialBase n) (Base n) r :=
  Ladic.functionFieldEquivOfAffineChart_germ (R := .of (PolynomialBase n))
    (K := Base n) (X := gluedBaseScheme n) (affineBaseToGlued n)
    (hi := affineBaseToGlued_open n) r

theorem equationFunctionFieldEquiv_germ (n : ℕ) (r : affineNormalization n) :
    equationFunctionFieldEquiv n
      (Ladic.affineChartToFunctionField (R := .of (affineNormalization n))
        (X := gluedScheme n) (affineToGlued n) (hi := affineToGlued_open n) r) =
      algebraMap (affineNormalization n) (embeddedField n) r :=
  Ladic.functionFieldEquivOfAffineChart_germ (R := .of (affineNormalization n))
    (K := embeddedField n) (X := gluedScheme n) (affineToGlued n)
    (hi := affineToGlued_open n) r

theorem baseFunctionFieldEquiv_X (n : ℕ) :
    baseFunctionFieldEquiv n
      (Ladic.affineChartToFunctionField (R := .of (PolynomialBase n))
        (X := gluedBaseScheme n) (affineBaseToGlued n)
        (hi := affineBaseToGlued_open n) Polynomial.X) =
      (RatFunc.X : Base n) := by
  rw [baseFunctionFieldEquiv_germ]
  rfl

theorem baseFunctionFieldEquiv_C (n : ℕ) (c : LaurentTower.Constants n) :
    baseFunctionFieldEquiv n
      (Ladic.affineChartToFunctionField (R := .of (PolynomialBase n))
        (X := gluedBaseScheme n) (affineBaseToGlued n)
        (hi := affineBaseToGlued_open n) (Polynomial.C c)) =
      algebraMap (LaurentTower.Constants n) (Base n) c := by
  rw [baseFunctionFieldEquiv_germ]
  exact IsScalarTower.algebraMap_apply (LaurentTower.Constants n) (PolynomialBase n)
    (Base n) c |>.symm

end Ree.RationalEquationField
