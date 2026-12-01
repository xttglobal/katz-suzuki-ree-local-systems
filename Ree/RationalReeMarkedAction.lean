/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalReeCurveAction
public import Ree.RationalCurveRestriction

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

theorem matrixCurveAction_borel (n : ℕ) (g : CoordinateBorelGroup n) :
    matrixCurveAction n (matrixGroupBorel n g) = borelCurveAction n g := by
  change curveConstantAutomorphism n
    (matrixFieldAction n (matrixGroupBorel n g))⁻¹ = curveGaloisAutomorphism n
      ((borelGaloisEquiv n g)⁻¹)
  rw [matrixFieldAction_borel]
  exact curveConstantAutomorphism_restrict n ((borelGaloisEquiv n g)⁻¹)

theorem matrixCurveAction_borel_over_base (n : ℕ) (g : CoordinateBorelGroup n) :
    (matrixCurveAction n (matrixGroupBorel n g)).hom ≫ gluedCoverMap n =
      gluedCoverMap n := by
  rw [matrixCurveAction_borel]
  exact borelCurveAction_over_base n g

theorem matrixCurveAction_borel_local (n : ℕ) (g : CoordinateBorelGroup n) :
    localToGlued n ≫ (matrixCurveAction n (matrixGroupBorel n g)).hom =
      (localSchemeAutomorphism n ((borelGaloisEquiv n g)⁻¹)).hom ≫ localToGlued n := by
  rw [matrixCurveAction_borel]
  exact curveGaloisAutomorphism_local n ((borelGaloisEquiv n g)⁻¹)

theorem matrixCurveAction_borel_fixes_markedGeometricPoint (n : ℕ)
    (g : CoordinateBorelGroup n) :
    markedGeometricPoint n ≫ (matrixCurveAction n (matrixGroupBorel n g)).hom =
      markedGeometricPoint n := by
  rw [matrixCurveAction_borel]
  exact borelCurveAction_fixes_markedGeometricPoint n g

theorem matrixCurveAction_borel_fixes_markedPoint (n : ℕ)
    (g : CoordinateBorelGroup n) :
    (matrixCurveAction n (matrixGroupBorel n g)).hom (markedPoint n) = markedPoint n := by
  rw [matrixCurveAction_borel]
  exact borelCurveAction_fixes_markedPoint n g

end Ree.RationalEquationField
