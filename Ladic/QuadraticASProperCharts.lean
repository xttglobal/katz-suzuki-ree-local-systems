/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASReciprocalLocalization
import Ree.ReeRationalBase
import Mathlib.RingTheory.Localization.Module

/- The proper Gaussian cover uses a localized infinity chart as its
common overlap. Direct reciprocal root maps prove the two localization
universal properties; no tensor/gauge transport is used. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Ree.InfinityChart
open scoped LaurentPolynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 3]

abbrev AffineAlgebra (K : Type) [Field K] := GaussianReciprocal.AffineAlgebra K
abbrev InfinityAlgebra (K : Type) [Field K] := GaussianReciprocal.InfinityAlgebra K
abbrev OverlapAlgebra (K : Type) [Field K] := GaussianReciprocal.OverlapAlgebra K

def infinityOverlapMap : InfinityAlgebra K →+* OverlapAlgebra K := algebraMap _ _
def affineOverlapMap : AffineAlgebra K →+* OverlapAlgebra K :=
  GaussianReciprocal.affineOverlapMap

def overlapCoefficient : K[T;T⁻¹] →+* OverlapAlgebra K :=
  LaurentPolynomial.eval₂ (GaussianReciprocal.infinityScalar (K := K)) (GaussianReciprocal.infinityCoordinateUnit (K := K))

instance overlapAlgebra : Algebra K[T;T⁻¹] (OverlapAlgebra K) := overlapCoefficient.toAlgebra

private theorem positiveCoefficient (p : K[X]) :
    overlapCoefficient (laurentCoordinate p) =
      infinityOverlapMap (algebraMap K[X] (InfinityAlgebra K) p) := by
  have h : (overlapCoefficient (K := K)).comp laurentCoordinate =
      (infinityOverlapMap (K := K)).comp (algebraMap K[X] (InfinityAlgebra K)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, laurentCoordinate, coe_eval₂RingHom, eval₂_C,
        overlapCoefficient, LaurentPolynomial.eval₂_C]
      rfl
    · simp only [RingHom.comp_apply, laurentCoordinate, coe_eval₂RingHom, eval₂_X,
        overlapCoefficient, LaurentPolynomial.eval₂_T, zpow_one]
      rfl
  exact RingHom.congr_fun h p

private theorem negativeCoefficient (p : K[X]) :
    overlapCoefficient (oppositeCoordinate p) = affineOverlapMap (algebraMap K[X] (AffineAlgebra K) p) := by
  have h : (overlapCoefficient (K := K)).comp oppositeCoordinate =
      (affineOverlapMap (K := K)).comp (algebraMap K[X] (AffineAlgebra K)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, oppositeCoordinate, coe_eval₂RingHom, eval₂_C,
        overlapCoefficient, LaurentPolynomial.eval₂_C, affineOverlapMap,
        GaussianReciprocal.affineOverlapMap_coefficient, eval₂_C]
    · simp only [RingHom.comp_apply, oppositeCoordinate, coe_eval₂RingHom, eval₂_X,
        overlapCoefficient, LaurentPolynomial.eval₂_T, affineOverlapMap,
        GaussianReciprocal.affineOverlapMap_coefficient, eval₂_X]
      simp
  exact RingHom.congr_fun h p

theorem infinityOverlapMap_base : (infinityOverlapMap (K := K)).comp
    (algebraMap K[X] (InfinityAlgebra K)) =
      (algebraMap K[T;T⁻¹] (OverlapAlgebra K)).comp laurentCoordinate :=
  RingHom.ext fun p => (positiveCoefficient p).symm

theorem affineOverlapMap_base : (affineOverlapMap (K := K)).comp
    (algebraMap K[X] (AffineAlgebra K)) =
      (algebraMap K[T;T⁻¹] (OverlapAlgebra K)).comp oppositeCoordinate :=
  RingHom.ext fun p => (negativeCoefficient p).symm

theorem infinityOverlapMap_localization :
    IsLocalization.Away (algebraMap K[X] (InfinityAlgebra K) X) (OverlapAlgebra K) := inferInstance

theorem affineOverlapMap_localization :
    letI := (affineOverlapMap (K := K)).toAlgebra
    IsLocalization.Away (algebraMap K[X] (AffineAlgebra K) X) (OverlapAlgebra K) :=
  GaussianReciprocal.affineOverlapMap_localization

def overlapBasis :
    Module.Basis (Fin (quadraticKummerPolynomial (X - X ^ 3 : K[X])).natDegree)
      K[T;T⁻¹] (OverlapAlgebra K) := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : Algebra K[X] (OverlapAlgebra K) :=
    ((algebraMap K[T;T⁻¹] (OverlapAlgebra K)).comp laurentCoordinate).toAlgebra
  letI : Module K[X] (OverlapAlgebra K) := Algebra.toModule
  letI : SMul K[X] (OverlapAlgebra K) := Algebra.toSMul
  letI : SMul K[T;T⁻¹] (OverlapAlgebra K) := Algebra.toSMul
  letI : SMul (InfinityAlgebra K) (OverlapAlgebra K) := Algebra.toSMul
  letI : IsScalarTower K[X] K[T;T⁻¹] (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (InfinityAlgebra K) (OverlapAlgebra K) :=
    IsScalarTower.of_algebraMap_eq' infinityOverlapMap_base.symm
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := laurentCoordinate_localization
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (InfinityAlgebra K) (Submonoid.powers (X : K[X])))
      (OverlapAlgebra K) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using infinityOverlapMap_localization (K := K)
  exact (quadraticKummerPowerBasis (X - X ^ 3 : K[X])).basis.localizationLocalization
    K[T;T⁻¹] (Submonoid.powers (X : K[X])) (OverlapAlgebra K)

instance overlap_free : Module.Free K[T;T⁻¹] (OverlapAlgebra K) := Module.Free.of_basis (overlapBasis (K := K))
instance overlap_finite : Module.Finite K[T;T⁻¹] (OverlapAlgebra K) := Module.Finite.of_basis (overlapBasis (K := K))

def affine : Scheme := Spec (.of (AffineAlgebra K))
def infinity : Scheme := Spec (.of (InfinityAlgebra K))
def overlap : Scheme := Spec (.of (OverlapAlgebra K))
def toAffine : overlap (K := K) ⟶ affine (K := K) :=
  Spec.map (CommRingCat.ofHom affineOverlapMap)
def toInfinity : overlap (K := K) ⟶ infinity (K := K) :=
  Spec.map (CommRingCat.ofHom infinityOverlapMap)

instance toAffine_open : IsOpenImmersion (toAffine (K := K)) := by
  letI := (affineOverlapMap (K := K)).toAlgebra
  letI := affineOverlapMap_localization (K := K)
  exact IsOpenImmersion.of_isLocalization (algebraMap K[X] (AffineAlgebra K) X)

instance toInfinity_open : IsOpenImmersion (toInfinity (K := K)) := by
  letI := infinityOverlapMap_localization (K := K)
  exact IsOpenImmersion.of_isLocalization (algebraMap K[X] (InfinityAlgebra K) X)

def curve : Scheme := pushout (toAffine (K := K)) toInfinity
def affineInclusion : affine (K := K) ⟶ curve (K := K) := pushout.inl _ _
def infinityInclusion : infinity (K := K) ⟶ curve (K := K) := pushout.inr _ _

instance affineInclusion_open : IsOpenImmersion (affineInclusion (K := K)) :=
  (binaryGluing_open toAffine toInfinity).1
instance infinityInclusion_open : IsOpenImmersion (infinityInclusion (K := K)) :=
  (binaryGluing_open toAffine toInfinity).2

theorem curve_covered (z : curve (K := K)) :
    (∃ x, affineInclusion x = z) ∨ (∃ y, infinityInclusion y = z) :=
  binaryGluing_jointly_surjective toAffine toInfinity z

theorem chart_ranks : Module.finrank K[X] (AffineAlgebra K) = 2 ∧
    Module.finrank K[X] (InfinityAlgebra K) = 2 :=
  ⟨quadraticKummerAlgebra_finrank _, quadraticKummerAlgebra_finrank _⟩

end Ladic.GaussianProper
