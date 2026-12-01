/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalCubicNativeOverlapUnitNorm
import Ree.OriginalCubicNativeAffineUnitSheafNorm
import Ladic.ActualSpecAffineUnitSheafNormDiagram

/-! The same original Laurent overlap carries its determinant unit-sheaf
norm. Both original chart norms commute with the overlap inclusions on
the full sheaves, not just global or chosen principal sections. The
ordinary norm comparison is already proved by the original localization
and supplies no sheaf-gluing hypothesis. -/
noncomputable section
namespace Ree.InfinityChart
open Polynomial AlgebraicGeometry CategoryTheory Ladic
open scoped LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K)

def originalCubicOverlapUnitSheafNorm :=
  actualFiniteFreeAffineUnitSheafNorm K[T;T⁻¹] (OverlapAlgebra n s)

theorem originalCubicAffineUnitSheafNorm_overlap :
    originalCubicAffineUnitSheafNorm n s ≫
        nativeSchemeOpenChartUnitCoefficient RationalBase.negative =
      nativeSchemeOpenChartUnitNormForward RationalBase.negative
        (actualFiniteFreeAffineProjection K[X] (QuadraticLocalCurveAlgebra n s))
        (actualFiniteFreeAffineProjection K[T;T⁻¹] (OverlapAlgebra n s))
        (toAffine n s)
        (actualSpecNormProjectionSquare oppositeCoordinate (affineOverlapMap n s)
          (affineOverlapMap_base n s))
        (originalCubicOverlapUnitSheafNorm n s) :=
  actualSpecAffineUnitSheafNormDiagram oppositeCoordinate (affineOverlapMap n s)
    (affineOverlapMap_base n s) (originalCubicAffineNorm_overlap n s)

theorem originalCubicInfinityUnitSheafNorm_overlap (hs : s ≠ 0) :
    originalCubicInfinityUnitSheafNorm n s ≫
        nativeSchemeOpenChartUnitCoefficient RationalBase.positive =
      nativeSchemeOpenChartUnitNormForward RationalBase.positive
        (actualFiniteFreeAffineProjection K[X] (CoordinateAlgebra n s))
        (actualFiniteFreeAffineProjection K[T;T⁻¹] (OverlapAlgebra n s))
        (toInfinity n s hs)
        (actualSpecNormProjectionSquare laurentCoordinate (infinityOverlapMap n s hs)
          (infinityOverlapMap_base n s hs))
        (originalCubicOverlapUnitSheafNorm n s) :=
  actualSpecAffineUnitSheafNormDiagram laurentCoordinate (infinityOverlapMap n s hs)
    (infinityOverlapMap_base n s hs) (originalCubicInfinityNorm_overlap n s hs)

end Ree.InfinityChart
