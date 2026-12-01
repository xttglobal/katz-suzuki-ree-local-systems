/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperInfinityPoint
import Ladic.PrimeASEtale
import Ladic.SchemeBinarySource
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Smoothness of the same proper Gaussian curve. Both charts have the
Artin--Schreier presentation after interchanging the coordinates; on the
infinity chart its AS coordinate is minus the reciprocal coordinate. The
proof uses the checked coordinate-ring equivalences and the two-chart
open cover. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory AlgebraicGeometry
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

instance gaussianAS_algebraSmooth : Algebra.Smooth K (QuadraticASCurveAlgebra K) := by
  letI : Algebra.Smooth K K[X] := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp K K[X] (QuadraticASCurveAlgebra K)

instance affine_algebraSmooth : Algebra.Smooth K (AffineAlgebra K) :=
  Algebra.Smooth.of_equiv (asAffineEquiv (K := K))

instance infinity_algebraSmooth : Algebra.Smooth K (InfinityAlgebra K) :=
  Algebra.Smooth.of_equiv
    ((quadraticASCurveEllipticEquiv K).trans (infinityEllipticEquiv (K := K)).symm)

theorem affineStructure_smooth :
    Smooth (affineInclusion (K := K) ≫ structureMap) := by
  rw [affineInclusion_structure]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

theorem infinityStructure_smooth :
    Smooth (infinityInclusion (K := K) ≫ structureMap) := by
  rw [infinityInclusion_structure]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

instance structureMap_smooth : Smooth (structureMap (K := K)) :=
  property_of_binary_source (@Smooth) affineInclusion infinityInclusion curve_covered
    structureMap affineStructure_smooth infinityStructure_smooth

end Ladic.GaussianProper
