/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperCharts
import Ladic.SchemeBinaryPullback
import Ladic.SchemeBinaryDescent
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/- The finite flat degree-two proper Gaussian cover of the
reciprocal-chart rational curve. Its proper scheme is the source needed
for the Picard norm and Tate sign. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Ree.InfinityChart
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 3]

def affineProjection : affine (K := K) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (AffineAlgebra K)))
def infinityProjection : infinity (K := K) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (InfinityAlgebra K)))
def overlapProjection : overlap (K := K) ⟶ Spec (.of K[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[T;T⁻¹] (OverlapAlgebra K)))

instance affineProjection_finite : IsFinite (affineProjection (K := K)) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K[X] (AffineAlgebra K))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance
instance infinityProjection_finite : IsFinite (infinityProjection (K := K)) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K[X] (InfinityAlgebra K))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance
instance affineProjection_flat : Flat (affineProjection (K := K)) := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap K[X] (AffineAlgebra K))))
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance
instance infinityProjection_flat : Flat (infinityProjection (K := K)) := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap K[X] (InfinityAlgebra K))))
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

theorem infinityOverlap_cartesian : IsPullback (toInfinity (K := K)) overlapProjection
    infinityProjection RationalBase.positive := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : Algebra K[X] (OverlapAlgebra K) :=
    ((algebraMap K[T;T⁻¹] (OverlapAlgebra K)).comp laurentCoordinate).toAlgebra
  letI : Module K[X] (OverlapAlgebra K) := Algebra.toModule
  letI : SMul K[X] (OverlapAlgebra K) := Algebra.toSMul
  letI : SMul K[T;T⁻¹] (OverlapAlgebra K) := Algebra.toSMul
  letI : IsScalarTower K[X] K[T;T⁻¹] (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (InfinityAlgebra K) (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' infinityOverlapMap_base.symm
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := laurentCoordinate_localization
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (InfinityAlgebra K) (Submonoid.powers (X : K[X])))
      (OverlapAlgebra K) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      infinityOverlapMap_localization (K := K)
  letI : Algebra.IsPushout K[X] (InfinityAlgebra K) K[T;T⁻¹] (OverlapAlgebra K) :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers (X : K[X]))
      K[T;T⁻¹] (InfinityAlgebra K) (OverlapAlgebra K)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K[X] (InfinityAlgebra K) K[T;T⁻¹] (OverlapAlgebra K))

theorem affineOverlap_cartesian : IsPullback (toAffine (K := K)) overlapProjection
    affineProjection RationalBase.negative := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : Algebra (AffineAlgebra K) (OverlapAlgebra K) :=
    (affineOverlapMap (K := K)).toAlgebra
  letI : Algebra K[X] (OverlapAlgebra K) :=
    ((algebraMap K[T;T⁻¹] (OverlapAlgebra K)).comp oppositeCoordinate).toAlgebra
  letI : Module K[X] (OverlapAlgebra K) := Algebra.toModule
  letI : SMul K[X] (OverlapAlgebra K) := Algebra.toSMul
  letI : SMul K[T;T⁻¹] (OverlapAlgebra K) := Algebra.toSMul
  letI : IsScalarTower K[X] K[T;T⁻¹] (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (AffineAlgebra K) (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' affineOverlapMap_base.symm
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := oppositeCoordinate_localization
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (AffineAlgebra K) (Submonoid.powers (X : K[X])))
      (OverlapAlgebra K) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using affineOverlapMap_localization (K := K)
  letI : Algebra.IsPushout K[X] (AffineAlgebra K) K[T;T⁻¹] (OverlapAlgebra K) :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers (X : K[X]))
      K[T;T⁻¹] (AffineAlgebra K) (OverlapAlgebra K)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K[X] (AffineAlgebra K) K[T;T⁻¹] (OverlapAlgebra K))

theorem projection_gluing : toAffine (K := K) ≫ (affineProjection ≫ RationalBase.affine) =
    toInfinity ≫ (infinityProjection ≫ RationalBase.infinity) := by
  rw [← Category.assoc, affineOverlap_cartesian.w,
    ← Category.assoc, infinityOverlap_cartesian.w]
  simp only [Category.assoc]
  exact congrArg (fun f => overlapProjection (K := K) ≫ f)
    (pushout.condition (f := RationalBase.negative) (g := RationalBase.positive))

def projection : curve (K := K) ⟶ RationalBase.base (K := K) :=
  pushout.desc (affineProjection ≫ RationalBase.affine)
    (infinityProjection ≫ RationalBase.infinity) projection_gluing

@[simp] theorem affineInclusion_projection : affineInclusion (K := K) ≫ projection =
    affineProjection ≫ RationalBase.affine := pushout.inl_desc _ _ _
@[simp] theorem infinityInclusion_projection : infinityInclusion (K := K) ≫ projection =
    infinityProjection ≫ RationalBase.infinity := pushout.inr_desc _ _ _

theorem projection_affine_cartesian : IsPullback (affineInclusion (K := K)) affineProjection
    projection RationalBase.affine :=
  binaryGluing_pullback_left toAffine toInfinity RationalBase.negative RationalBase.positive
    affineProjection infinityProjection overlapProjection projection
    affineInclusion_projection infinityInclusion_projection infinityOverlap_cartesian

theorem projection_infinity_cartesian : IsPullback (infinityInclusion (K := K)) infinityProjection
    projection RationalBase.infinity :=
  binaryGluing_pullback_right toAffine toInfinity RationalBase.negative RationalBase.positive
    affineProjection infinityProjection overlapProjection projection
    affineInclusion_projection infinityInclusion_projection affineOverlap_cartesian

instance projection_finite : IsFinite (projection (K := K)) :=
  property_of_binary_pullbacks (@IsFinite) RationalBase.affine RationalBase.infinity
    RationalBase.covered projection affineInclusion infinityInclusion affineProjection infinityProjection
    projection_affine_cartesian projection_infinity_cartesian
    affineProjection_finite infinityProjection_finite

instance projection_flat : Flat (projection (K := K)) :=
  property_of_binary_pullbacks (@Flat) RationalBase.affine RationalBase.infinity
    RationalBase.covered projection affineInclusion infinityInclusion affineProjection infinityProjection
    projection_affine_cartesian projection_infinity_cartesian
    affineProjection_flat infinityProjection_flat

def structureMap : curve (K := K) ⟶ Spec (.of K) := projection ≫ RationalBase.structureMap

instance structureMap_proper : IsProper (structureMap (K := K)) := by
  unfold structureMap
  infer_instance

end Ladic.GaussianProper
