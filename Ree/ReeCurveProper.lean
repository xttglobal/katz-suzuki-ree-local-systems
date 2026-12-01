/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeRationalBase
public import Ladic.SchemeBinaryPullback
public import Ladic.SchemeBinaryDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

@[expose] public noncomputable section

/-! # A finite cubic map and properness of the glued curve

Both overlap squares are localization pushouts on rings and hence cartesian
on schemes. The degree-three monic covers therefore glue to a finite
morphism to the proper reciprocal-chart rational base. The structural map of
the glued curve is proper. The degree statement here is the explicit
free-module rank three on both covering base charts.

This is the classical finite Artin–Schreier compactification construction.
The phase attribution is inherited from ReeInfinityChart.
-/

namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]

theorem infinityOverlapMap_base (n : ℕ) (s : K) (hs : s ≠ 0) :
    (infinityOverlapMap n s hs).comp (algebraMap K[X] (CoordinateAlgebra n s)) =
      (algebraMap K[T;T⁻¹] (OverlapAlgebra n s)).comp laurentCoordinate := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  apply RingHom.ext
  intro p
  change (tensorOverlapEquiv n s hs)
      (Algebra.TensorProduct.includeRight (algebraMap K[X] (CoordinateAlgebra n s) p)) = _
  rw [AlgHom.commutes]
  change (tensorOverlapEquiv n s hs)
      (algebraMap K[T;T⁻¹] (K[T;T⁻¹] ⊗[K[X]] CoordinateAlgebra n s)
        (laurentCoordinate p)) = _
  exact (tensorOverlapEquiv n s hs).commutes _

theorem affineOverlapMap_base (n : ℕ) (s : K) :
    (affineOverlapMap n s).comp (algebraMap K[X] (QuadraticLocalCurveAlgebra n s)) =
      (algebraMap K[T;T⁻¹] (OverlapAlgebra n s)).comp oppositeCoordinate := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  apply RingHom.ext
  intro p
  change (affineTensorOverlapEquiv n s)
      (Algebra.TensorProduct.includeRight
        (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) p)) = _
  rw [AlgHom.commutes]
  change (affineTensorOverlapEquiv n s)
      (algebraMap K[T;T⁻¹] (K[T;T⁻¹] ⊗[K[X]] QuadraticLocalCurveAlgebra n s)
        (oppositeCoordinate p)) = _
  exact (affineTensorOverlapEquiv n s).commutes _

def overlapProjection (n : ℕ) (s : K) : overlap n s ⟶ Spec (.of K[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[T;T⁻¹] (OverlapAlgebra n s)))

theorem infinityOverlap_cartesian (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsPullback (toInfinity n s hs) (overlapProjection n s)
      (projection n s) RationalBase.positive := by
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
  letI : Algebra.IsPushout K[X] (CoordinateAlgebra n s) K[T;T⁻¹] (OverlapAlgebra n s) :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers (X : K[X]))
      K[T;T⁻¹] (CoordinateAlgebra n s) (OverlapAlgebra n s)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K[X] (CoordinateAlgebra n s)
      K[T;T⁻¹] (OverlapAlgebra n s))

theorem affineOverlap_cartesian (n : ℕ) (s : K) :
    IsPullback (toAffine n s) (overlapProjection n s)
      (quadraticLocalCurveProjection n s) RationalBase.negative := by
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
  letI : Algebra.IsPushout K[X] (QuadraticLocalCurveAlgebra n s) K[T;T⁻¹]
      (OverlapAlgebra n s) :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers (X : K[X]))
      K[T;T⁻¹] (QuadraticLocalCurveAlgebra n s) (OverlapAlgebra n s)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K[X] (QuadraticLocalCurveAlgebra n s)
      K[T;T⁻¹] (OverlapAlgebra n s))

theorem projection_gluing (n : ℕ) (s : K) (hs : s ≠ 0) :
    toAffine n s ≫ (quadraticLocalCurveProjection n s ≫ RationalBase.affine) =
      toInfinity n s hs ≫ (projection n s ≫ RationalBase.infinity) := by
  rw [← Category.assoc, (affineOverlap_cartesian n s).w,
    ← Category.assoc, (infinityOverlap_cartesian n s hs).w]
  simp only [Category.assoc]
  exact congrArg (fun f => overlapProjection n s ≫ f)
    (pushout.condition (f := RationalBase.negative) (g := RationalBase.positive))

def cubicMap (n : ℕ) (s : K) (hs : s ≠ 0) :
    gluedCurve n s hs ⟶ RationalBase.base (K := K) :=
  pushout.desc (quadraticLocalCurveProjection n s ≫ RationalBase.affine)
    (projection n s ≫ RationalBase.infinity) (projection_gluing n s hs)

@[simp] theorem affineInclusion_cubicMap (n : ℕ) (s : K) (hs : s ≠ 0) :
    affineInclusion n s hs ≫ cubicMap n s hs =
      quadraticLocalCurveProjection n s ≫ RationalBase.affine :=
  pushout.inl_desc _ _ _

@[simp] theorem infinityInclusion_cubicMap (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityInclusion n s hs ≫ cubicMap n s hs = projection n s ≫ RationalBase.infinity :=
  pushout.inr_desc _ _ _

theorem cubicMap_affine_cartesian (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsPullback (affineInclusion n s hs) (quadraticLocalCurveProjection n s)
      (cubicMap n s hs) RationalBase.affine :=
  binaryGluing_pullback_left (toAffine n s) (toInfinity n s hs)
    RationalBase.negative RationalBase.positive
    (quadraticLocalCurveProjection n s) (projection n s) (overlapProjection n s)
    (cubicMap n s hs) (affineInclusion_cubicMap n s hs) (infinityInclusion_cubicMap n s hs)
    (infinityOverlap_cartesian n s hs)

theorem cubicMap_infinity_cartesian (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsPullback (infinityInclusion n s hs) (projection n s)
      (cubicMap n s hs) RationalBase.infinity :=
  binaryGluing_pullback_right (toAffine n s) (toInfinity n s hs)
    RationalBase.negative RationalBase.positive
    (quadraticLocalCurveProjection n s) (projection n s) (overlapProjection n s)
    (cubicMap n s hs) (affineInclusion_cubicMap n s hs) (infinityInclusion_cubicMap n s hs)
    (affineOverlap_cartesian n s)

instance cubicMap_finite (n : ℕ) (s : K) (hs : s ≠ 0) : IsFinite (cubicMap n s hs) :=
  property_of_binary_pullbacks (@IsFinite) RationalBase.affine RationalBase.infinity
    RationalBase.covered (cubicMap n s hs) (affineInclusion n s hs) (infinityInclusion n s hs)
    (quadraticLocalCurveProjection n s) (projection n s)
    (cubicMap_affine_cartesian n s hs) (cubicMap_infinity_cartesian n s hs)
    (quadraticLocalCurve_finite_etale n s).1 (projection_finite n s)

/-- Explicit rank three on both base charts of the cartesian presentation. -/
theorem cubicMap_chart_ranks (n : ℕ) (s : K) :
    Module.finrank K[X] (QuadraticLocalCurveAlgebra n s) = 3 ∧
      Module.finrank K[X] (CoordinateAlgebra n s) = 3 :=
  ⟨primeASAlgebra_finrank 3 _, coordinateAlgebra_finrank n s⟩

theorem cubicMap_structure (n : ℕ) (s : K) (hs : s ≠ 0) :
    cubicMap n s hs ≫ RationalBase.structureMap = gluedStructure n s hs := by
  apply pushout.hom_ext
  · change affineInclusion n s hs ≫ (cubicMap n s hs ≫ RationalBase.structureMap) =
      affineInclusion n s hs ≫ gluedStructure n s hs
    rw [← Category.assoc, affineInclusion_cubicMap, Category.assoc,
      RationalBase.affine_structure, affineInclusion_structure]
    rfl
  · change infinityInclusion n s hs ≫ (cubicMap n s hs ≫ RationalBase.structureMap) =
      infinityInclusion n s hs ≫ gluedStructure n s hs
    rw [← Category.assoc, infinityInclusion_cubicMap, Category.assoc,
      RationalBase.infinity_structure, infinityInclusion_structure]
    rfl

instance gluedStructure_proper (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsProper (gluedStructure n s hs) := by
  rw [← cubicMap_structure n s hs]
  infer_instance

end Ree.InfinityChart
