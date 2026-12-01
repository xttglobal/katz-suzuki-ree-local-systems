/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalCubicNativeChartUnitNorm
import Mathlib.RingTheory.Localization.NormTrace

/-! Localization compatibility of the determinant norms along both
original chart maps into the same original Laurent overlap. The base
changes are the two reciprocal coordinate maps. -/
noncomputable section
namespace Ree.InfinityChart
open Polynomial CategoryTheory AlgebraicGeometry Ladic
open scoped LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K)

theorem originalCubicAffineNorm_overlap (z : QuadraticLocalCurveAlgebra n s) :
    Algebra.norm K[T;T⁻¹] (affineOverlapMap n s z) =
      oppositeCoordinate (Algebra.norm K[X] z) := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : Algebra (QuadraticLocalCurveAlgebra n s) (OverlapAlgebra n s) :=
    (affineOverlapMap n s).toAlgebra
  letI : Algebra K[X] (OverlapAlgebra n s) :=
    ((algebraMap K[T;T⁻¹] (OverlapAlgebra n s)).comp oppositeCoordinate).toAlgebra
  letI : Module K[X] (OverlapAlgebra n s) := Algebra.toModule
  letI : SMul K[X] (OverlapAlgebra n s) := Algebra.toSMul
  letI : SMul K[T;T⁻¹] (OverlapAlgebra n s) := Algebra.toSMul
  letI : IsScalarTower K[X] K[T;T⁻¹] (OverlapAlgebra n s) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (QuadraticLocalCurveAlgebra n s) (OverlapAlgebra n s) :=
    IsScalarTower.of_algebraMap_eq' (affineOverlapMap_base n s).symm
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := oppositeCoordinate_localization
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (QuadraticLocalCurveAlgebra n s) (Submonoid.powers (X : K[X])))
      (OverlapAlgebra n s) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using affineOverlapMap_localization n s
  exact Algebra.norm_localization K[X] (Submonoid.powers (X : K[X])) z

theorem originalCubicInfinityNorm_overlap (hs : s ≠ 0) (z : CoordinateAlgebra n s) :
    Algebra.norm K[T;T⁻¹] (infinityOverlapMap n s hs z) =
      laurentCoordinate (Algebra.norm K[X] z) := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : Algebra (CoordinateAlgebra n s) (OverlapAlgebra n s) :=
    (infinityOverlapMap n s hs).toAlgebra
  letI : Algebra K[X] (OverlapAlgebra n s) :=
    ((algebraMap K[T;T⁻¹] (OverlapAlgebra n s)).comp laurentCoordinate).toAlgebra
  letI : Module K[X] (OverlapAlgebra n s) := Algebra.toModule
  letI : SMul K[X] (OverlapAlgebra n s) := Algebra.toSMul
  letI : SMul K[T;T⁻¹] (OverlapAlgebra n s) := Algebra.toSMul
  letI : IsScalarTower K[X] K[T;T⁻¹] (OverlapAlgebra n s) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (CoordinateAlgebra n s) (OverlapAlgebra n s) :=
    IsScalarTower.of_algebraMap_eq' (infinityOverlapMap_base n s hs).symm
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := laurentCoordinate_localization
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (CoordinateAlgebra n s) (Submonoid.powers (X : K[X])))
      (OverlapAlgebra n s) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using infinityOverlapMap_localization n s hs
  exact Algebra.norm_localization K[X] (Submonoid.powers (X : K[X])) z

theorem originalCubicAffineUnitNorm_overlap (u : (QuadraticLocalCurveAlgebra n s)ˣ) :
    Units.map (Algebra.norm K[T;T⁻¹])
        (Units.map (affineOverlapMap n s).toMonoidHom u) =
      Units.map (oppositeCoordinate (K := K)).toMonoidHom (originalCubicAffineUnitNorm n s u) := by
  apply Units.ext
  exact originalCubicAffineNorm_overlap n s u.val

theorem originalCubicInfinityUnitNorm_overlap (hs : s ≠ 0) (u : (CoordinateAlgebra n s)ˣ) :
    Units.map (Algebra.norm K[T;T⁻¹])
        (Units.map (infinityOverlapMap n s hs).toMonoidHom u) =
      Units.map (laurentCoordinate (K := K)).toMonoidHom (originalCubicInfinityUnitNorm n s u) := by
  apply Units.ext
  exact originalCubicInfinityNorm_overlap n s hs u.val

end Ree.InfinityChart
