/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeInfinityDeck

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]

def infinityToOverlapAlg (n : ℕ) (s : K) (hs : s ≠ 0) :
    CoordinateAlgebra n s →ₐ[K] OverlapAlgebra n s where
  toRingHom := infinityOverlapMap n s hs
  commutes' k := RingHom.congr_fun (infinityOverlapMap_constants n s hs) k

def affineToOverlapAlg (n : ℕ) (s : K) :
    QuadraticLocalCurveAlgebra n s →ₐ[K] OverlapAlgebra n s where
  toRingHom := affineOverlapMap n s
  commutes' k := RingHom.congr_fun (affineOverlapMap_constants n s) k

@[simp] theorem infinityToOverlapAlg_U (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityToOverlapAlg n s hs (infinityU n s) =
      algebraMap K[T;T⁻¹] _ (LaurentPolynomial.T 1) := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  change (tensorOverlapEquiv n s hs)
    (Algebra.TensorProduct.includeRight (algebraMap K[X] (CoordinateAlgebra n s) X)) = _
  rw [AlgHom.commutes]
  change (tensorOverlapEquiv n s hs)
    (algebraMap K[T;T⁻¹] _ (laurentCoordinate X)) = _
  rw [AlgEquiv.commutes]
  simp only [laurentCoordinate, coe_eval₂RingHom, eval₂_X]

@[simp] theorem affineToOverlapAlg_X (n : ℕ) (s : K) :
    affineToOverlapAlg n s (quadraticLocalCurveX n s) =
      algebraMap K[T;T⁻¹] _ (LaurentPolynomial.T (-1)) := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  change (affineTensorOverlapEquiv n s)
    (Algebra.TensorProduct.includeRight (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) X)) = _
  rw [AlgHom.commutes]
  change (affineTensorOverlapEquiv n s)
    (algebraMap K[T;T⁻¹] _ (oppositeCoordinate X)) = _
  rw [AlgEquiv.commutes]
  simp only [oppositeCoordinate, coe_eval₂RingHom, eval₂_X]

@[simp] theorem affineToOverlapAlg_Y (n : ℕ) (s : K) :
    affineToOverlapAlg n s (quadraticLocalCurveY n s) =
      primeASGenerator 3 (oppositePhase n s) := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  exact primeASTensorForward_generator 3 (B := K[T;T⁻¹]) (quadraticLocalCubicPhase n s)

theorem overlap_coordinate_inverse (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityToOverlapAlg n s hs (infinityU n s) *
      affineToOverlapAlg n s (quadraticLocalCurveX n s) = 1 := by
  rw [infinityToOverlapAlg_U, affineToOverlapAlg_X, ← map_mul,
    ← LaurentPolynomial.T_add]
  simp

theorem overlap_coordinate_scaling (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityToOverlapAlg n s hs (infinityV n s) =
      infinityToOverlapAlg n s hs (infinityU n s) ^ scaleExponent n *
        affineToOverlapAlg n s (quadraticLocalCurveY n s) := by
  rw [infinityToOverlapAlg_U, affineToOverlapAlg_Y, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  exact tensorOverlapEquiv_root n s hs

section OverlapExtension
variable (n : ℕ) (s : K) (hs : s ≠ 0)

def overlapInfinityAlgebra : Algebra (CoordinateAlgebra n s) (OverlapAlgebra n s) :=
  (infinityOverlapMap n s hs).toAlgebra

theorem overlapInfinityTower :
    letI := overlapInfinityAlgebra n s hs
    IsScalarTower K (CoordinateAlgebra n s) (OverlapAlgebra n s) := by
  letI := overlapInfinityAlgebra n s hs
  exact IsScalarTower.of_algebraMap_eq fun k => (infinityToOverlapAlg n s hs).commutes k |>.symm

theorem overlap_U_unit : IsUnit (infinityToOverlapAlg n s hs (infinityU n s)) := by
  letI := overlapInfinityAlgebra n s hs
  letI : IsLocalization.Away (infinityU n s) (OverlapAlgebra n s) :=
    infinityOverlapMap_localization n s hs
  exact IsLocalization.Away.algebraMap_isUnit (infinityU n s)

def extendOverlap (a : CoordinateAlgebra n s →ₐ[K] CoordinateAlgebra n s)
    (ha : IsUnit (infinityToOverlapAlg n s hs (a (infinityU n s)))) :
    OverlapAlgebra n s →ₐ[K] OverlapAlgebra n s := by
  letI := overlapInfinityAlgebra n s hs
  letI := overlapInfinityTower n s hs
  letI : IsLocalization.Away (infinityU n s) (OverlapAlgebra n s) :=
    infinityOverlapMap_localization n s hs
  exact IsLocalization.Away.liftAlgHom (infinityU n s)
    (f := (infinityToOverlapAlg n s hs).comp a) ha

@[simp] theorem extendOverlap_apply
    (a : CoordinateAlgebra n s →ₐ[K] CoordinateAlgebra n s)
    (ha : IsUnit (infinityToOverlapAlg n s hs (a (infinityU n s)))) (z : CoordinateAlgebra n s) :
    extendOverlap n s hs a ha (infinityToOverlapAlg n s hs z) =
      infinityToOverlapAlg n s hs (a z) := by
  letI := overlapInfinityAlgebra n s hs
  letI := overlapInfinityTower n s hs
  letI : IsLocalization.Away (infinityU n s) (OverlapAlgebra n s) :=
    infinityOverlapMap_localization n s hs
  exact IsLocalization.Away.lift_eq (S := OverlapAlgebra n s) (infinityU n s)
    (g := ((infinityToOverlapAlg n s hs).comp a).toRingHom) ha z

theorem overlap_hom_ext {f g : OverlapAlgebra n s →ₐ[K] OverlapAlgebra n s}
    (h : ∀ z, f (infinityToOverlapAlg n s hs z) = g (infinityToOverlapAlg n s hs z)) : f = g := by
  letI := overlapInfinityAlgebra n s hs
  letI : IsLocalization.Away (infinityU n s) (OverlapAlgebra n s) :=
    infinityOverlapMap_localization n s hs
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (infinityU n s))
  apply RingHom.ext
  intro z
  exact h z

def extendOverlapEquiv (a : CoordinateAlgebra n s ≃ₐ[K] CoordinateAlgebra n s)
    (ha : IsUnit (infinityToOverlapAlg n s hs (a (infinityU n s))))
    (hai : IsUnit (infinityToOverlapAlg n s hs (a.symm (infinityU n s)))) :
    OverlapAlgebra n s ≃ₐ[K] OverlapAlgebra n s :=
  AlgEquiv.ofAlgHom (extendOverlap n s hs a.toAlgHom ha)
    (extendOverlap n s hs a.symm.toAlgHom hai)
    (by apply overlap_hom_ext n s hs; intro z; simp)
    (by apply overlap_hom_ext n s hs; intro z; simp)

@[simp] theorem extendOverlapEquiv_apply
    (a : CoordinateAlgebra n s ≃ₐ[K] CoordinateAlgebra n s)
    (ha : IsUnit (infinityToOverlapAlg n s hs (a (infinityU n s))))
    (hai : IsUnit (infinityToOverlapAlg n s hs (a.symm (infinityU n s)))) (z : CoordinateAlgebra n s) :
    extendOverlapEquiv n s hs a ha hai (infinityToOverlapAlg n s hs z) =
      infinityToOverlapAlg n s hs (a z) := extendOverlap_apply n s hs a.toAlgHom ha z

def overlapCubicEquiv (c : ZMod 3) : OverlapAlgebra n s ≃ₐ[K] OverlapAlgebra n s :=
  extendOverlapEquiv n s hs (infinityCubicEquiv n s c)
    (by simpa using overlap_U_unit n s hs)
    (by
      have he : (infinityCubicEquiv n s c).symm (infinityU n s) = infinityU n s := by
        apply (infinityCubicEquiv n s c).injective
        simp
      rw [he]
      exact overlap_U_unit n s hs)

@[simp] theorem overlapCubicEquiv_infinity (c : ZMod 3) (z : CoordinateAlgebra n s) :
    overlapCubicEquiv n s hs c (infinityToOverlapAlg n s hs z) =
      infinityToOverlapAlg n s hs (infinityCubicEquiv n s c z) := by
  simp [overlapCubicEquiv]

def overlapReflection : OverlapAlgebra n s ≃ₐ[K] OverlapAlgebra n s :=
  extendOverlapEquiv n s hs (infinityReflection n s hs)
    (by simpa using (overlap_U_unit n s hs).neg)
    (by
      have he : (infinityReflection n s hs).symm (infinityU n s) = -infinityU n s := by
        apply (infinityReflection n s hs).injective
        simp
      rw [he, map_neg]
      exact (overlap_U_unit n s hs).neg)

@[simp] theorem overlapReflection_infinity (z : CoordinateAlgebra n s) :
    overlapReflection n s hs (infinityToOverlapAlg n s hs z) =
      infinityToOverlapAlg n s hs (infinityReflection n s hs z) := by
  simp [overlapReflection]

end OverlapExtension

theorem overlapCubicEquiv_affine (n : ℕ) (s : K) (hs : s ≠ 0) (c : ZMod 3) :
    (overlapCubicEquiv n s hs c).toAlgHom.comp (affineToOverlapAlg n s) =
      (affineToOverlapAlg n s).comp
        (quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd c)).toAlgHom := by
  apply quadraticLocalCurve_hom_ext n s
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, quadraticLocalCurveCubicAction_X]
    apply (overlap_U_unit n s hs).mul_left_cancel
    have h := congrArg (overlapCubicEquiv n s hs c) (overlap_coordinate_inverse n s hs)
    simp only [map_mul, map_one, overlapCubicEquiv_infinity, infinityCubicEquiv_U] at h
    exact h.trans (overlap_coordinate_inverse n s hs).symm
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, quadraticLocalCurveCubicAction_Y,
      show (Multiplicative.ofAdd c).toAdd = c from rfl, map_add, AlgHom.commutes]
    apply ((overlap_U_unit n s hs).pow (scaleExponent n)).mul_left_cancel
    have h := congrArg (overlapCubicEquiv n s hs c) (overlap_coordinate_scaling n s hs)
    simp only [map_mul, map_pow, map_add, AlgHom.commutes, overlapCubicEquiv_infinity,
      infinityCubicEquiv_U, infinityCubicEquiv_V] at h
    rw [← h, overlap_coordinate_scaling]
    ring

theorem overlapReflection_affine (n : ℕ) (s : K) (hs : s ≠ 0) :
    (overlapReflection n s hs).toAlgHom.comp (affineToOverlapAlg n s) =
      (affineToOverlapAlg n s).comp (quadraticLocalCurveReflection n s).toAlgHom := by
  apply quadraticLocalCurve_hom_ext n s
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, quadraticLocalCurveReflection_X, map_neg]
    apply (overlap_U_unit n s hs).neg.mul_left_cancel
    have h := congrArg (overlapReflection n s hs) (overlap_coordinate_inverse n s hs)
    simp only [map_mul, map_one, overlapReflection_infinity, infinityReflection_U, map_neg] at h
    rw [neg_mul_neg]
    exact h.trans (overlap_coordinate_inverse n s hs).symm
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, quadraticLocalCurveReflection_Y]
    apply ((overlap_U_unit n s hs).pow (scaleExponent n)).neg.mul_left_cancel
    have h := congrArg (overlapReflection n s hs) (overlap_coordinate_scaling n s hs)
    simp only [map_mul, map_pow, map_neg, overlapReflection_infinity,
      infinityReflection_U, infinityReflection_V, Odd.neg_pow (scaleExponent_odd n)] at h
    rw [← h, overlap_coordinate_scaling, neg_mul]

end Ree.InfinityChart
