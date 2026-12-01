/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticKummerAlgebra
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/- Direct reciprocal gluing of the two Gaussian charts. The common ring
is the localization of the infinity chart, without a polynomial tensor
comparison or a transported gauge algebra. -/
noncomputable section
namespace Ladic.GaussianReciprocal
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K]

abbrev AffineAlgebra (K : Type) [Field K] := QuadraticKummerAlgebra (X ^ 3 - X : K[X])
abbrev InfinityAlgebra (K : Type) [Field K] := QuadraticKummerAlgebra (X - X ^ 3 : K[X])
abbrev AffineOverlap (K : Type) [Field K] :=
  Localization.Away (algebraMap K[X] (AffineAlgebra K) X)
abbrev OverlapAlgebra (K : Type) [Field K] :=
  Localization.Away (algebraMap K[X] (InfinityAlgebra K) X)

def affineCoordinateUnit : (AffineOverlap K)ˣ where
  val := algebraMap (AffineAlgebra K) (AffineOverlap K) (algebraMap K[X] (AffineAlgebra K) X)
  inv := IsLocalization.Away.invSelf (algebraMap K[X] (AffineAlgebra K) X)
  val_inv := IsLocalization.Away.mul_invSelf _
  inv_val := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _

def infinityCoordinateUnit : (OverlapAlgebra K)ˣ where
  val := algebraMap (InfinityAlgebra K) (OverlapAlgebra K) (algebraMap K[X] (InfinityAlgebra K) X)
  inv := IsLocalization.Away.invSelf (algebraMap K[X] (InfinityAlgebra K) X)
  val_inv := IsLocalization.Away.mul_invSelf _
  inv_val := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _

def affineRoot : AffineOverlap K := algebraMap (AffineAlgebra K) (AffineOverlap K)
  (quadraticKummerGenerator (X ^ 3 - X : K[X]))
def infinityRoot : OverlapAlgebra K := algebraMap (InfinityAlgebra K) (OverlapAlgebra K)
  (quadraticKummerGenerator (X - X ^ 3 : K[X]))
def affineScalar : K →+* AffineOverlap K :=
  (algebraMap (AffineAlgebra K) (AffineOverlap K)).comp
    ((algebraMap K[X] (AffineAlgebra K)).comp C)
def infinityScalar : K →+* OverlapAlgebra K :=
  (algebraMap (InfinityAlgebra K) (OverlapAlgebra K)).comp
    ((algebraMap K[X] (InfinityAlgebra K)).comp C)

theorem affineRoot_square : affineRoot (K := K) ^ 2 =
    ((affineCoordinateUnit (K := K)) : AffineOverlap K) ^ 3 - (↑(affineCoordinateUnit (K := K)) : AffineOverlap K) := by
  unfold affineRoot affineCoordinateUnit
  rw [← map_pow, quadraticKummerGenerator_equation, map_sub, map_pow, map_sub, map_pow]

theorem infinityRoot_square : infinityRoot (K := K) ^ 2 =
    ((infinityCoordinateUnit (K := K)) : OverlapAlgebra K) - (↑(infinityCoordinateUnit (K := K)) : OverlapAlgebra K) ^ 3 := by
  unfold infinityRoot infinityCoordinateUnit
  rw [← map_pow, quadraticKummerGenerator_equation, map_sub, map_pow, map_sub, map_pow]

private theorem reciprocalSquare {A : Type*} [CommRing A] (u : Aˣ) (v : A)
    (h : v ^ 2 = (u : A) - (u : A) ^ 3) :
    ((↑u⁻¹ : A) ^ 2 * v) ^ 2 = (↑u⁻¹ : A) ^ 3 - (↑u⁻¹ : A) := by
  rw [mul_pow, h]
  calc
    _ = (↑u⁻¹ : A) ^ 3 * ((u : A) * ↑u⁻¹) -
      (↑u⁻¹ : A) * ((u : A) * ↑u⁻¹) ^ 3 := by ring
    _ = _ := by simp

private theorem reciprocalSquare' {A : Type*} [CommRing A] (u : Aˣ) (v : A)
    (h : v ^ 2 = (u : A) ^ 3 - (u : A)) :
    ((↑u⁻¹ : A) ^ 2 * v) ^ 2 = (↑u⁻¹ : A) - (↑u⁻¹ : A) ^ 3 := by
  rw [mul_pow, h]
  calc
    _ = (↑u⁻¹ : A) * ((u : A) * ↑u⁻¹) ^ 3 -
      (↑u⁻¹ : A) ^ 3 * ((u : A) * ↑u⁻¹) := by ring
    _ = _ := by simp

private def directKummerMap {A B : Type*} [CommRing A] [CommRing B]
    [Nontrivial A] (f : A →+* B) (a : A) (v : B) (h : v ^ 2 = f a) :
    QuadraticKummerAlgebra a →+* B :=
  AdjoinRoot.lift f v (by rw [quadraticKummerPolynomial_eval₂]; exact sub_eq_zero.mpr h)

private theorem directKummerMap_coefficient {A B : Type*} [CommRing A] [CommRing B]
    [Nontrivial A] (f : A →+* B) (a : A) (v : B) (h : v ^ 2 = f a) (p : A) :
    directKummerMap f a v h (algebraMap A (QuadraticKummerAlgebra a) p) = f p :=
  AdjoinRoot.lift_of _

private theorem directKummerMap_root {A B : Type*} [CommRing A] [CommRing B]
    [Nontrivial A] (f : A →+* B) (a : A) (v : B) (h : v ^ 2 = f a) :
    directKummerMap f a v h (quadraticKummerGenerator a) = v := AdjoinRoot.lift_root _

def affineOverlapMap : AffineAlgebra K →+* OverlapAlgebra K :=
  directKummerMap (A := K[X]) (B := OverlapAlgebra K)
    (eval₂RingHom (infinityScalar (K := K))
      (↑(infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K))
    (X ^ 3 - X : K[X])
    ((↑(infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) ^ 2 * infinityRoot (K := K)) (by
      change _ = (X ^ 3 - X : K[X]).eval₂ (infinityScalar (K := K))
        (↑(infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K)
      rw [eval₂_sub, eval₂_pow, eval₂_X]
      exact reciprocalSquare (infinityCoordinateUnit (K := K)) (infinityRoot (K := K))
        (infinityRoot_square (K := K)))

def infinityToAffine : InfinityAlgebra K →+* AffineOverlap K :=
  directKummerMap (A := K[X]) (B := AffineOverlap K)
    (eval₂RingHom (affineScalar (K := K))
      (↑(affineCoordinateUnit (K := K))⁻¹ : AffineOverlap K))
    (X - X ^ 3 : K[X])
    ((↑(affineCoordinateUnit (K := K))⁻¹ : AffineOverlap K) ^ 2 * affineRoot (K := K)) (by
      change _ = (X - X ^ 3 : K[X]).eval₂ (affineScalar (K := K))
        (↑(affineCoordinateUnit (K := K))⁻¹ : AffineOverlap K)
      rw [eval₂_sub, eval₂_pow, eval₂_X]
      exact reciprocalSquare' (affineCoordinateUnit (K := K)) (affineRoot (K := K))
        (affineRoot_square (K := K)))

@[simp] theorem affineOverlapMap_coefficient (p : K[X]) :
    affineOverlapMap (algebraMap K[X] (AffineAlgebra K) p) =
      p.eval₂ infinityScalar (↑(infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) := directKummerMap_coefficient _ _ _ _ _
@[simp] theorem infinityToAffine_coefficient (p : K[X]) :
    infinityToAffine (algebraMap K[X] (InfinityAlgebra K) p) =
      p.eval₂ affineScalar (↑(affineCoordinateUnit (K := K))⁻¹ : AffineOverlap K) := directKummerMap_coefficient _ _ _ _ _
@[simp] theorem affineOverlapMap_root :
    affineOverlapMap (quadraticKummerGenerator (X ^ 3 - X : K[X])) =
      (↑(infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) ^ 2 * infinityRoot := directKummerMap_root _ _ _ _
@[simp] theorem infinityToAffine_root :
    infinityToAffine (quadraticKummerGenerator (X - X ^ 3 : K[X])) =
      (↑(affineCoordinateUnit (K := K))⁻¹ : AffineOverlap K) ^ 2 * affineRoot := directKummerMap_root _ _ _ _

def forward : AffineOverlap K →+* OverlapAlgebra K :=
  IsLocalization.Away.lift (algebraMap K[X] (AffineAlgebra K) X)
    (g := affineOverlapMap) (by
      rw [affineOverlapMap_coefficient, eval₂_X]
      exact ((infinityCoordinateUnit (K := K))⁻¹).isUnit)
def backward : OverlapAlgebra K →+* AffineOverlap K :=
  IsLocalization.Away.lift (algebraMap K[X] (InfinityAlgebra K) X)
    (g := infinityToAffine) (by
      rw [infinityToAffine_coefficient, eval₂_X]
      exact ((affineCoordinateUnit (K := K))⁻¹).isUnit)

@[simp] theorem forward_coefficient (x : AffineAlgebra K) :
    forward (algebraMap (AffineAlgebra K) (AffineOverlap K) x) = affineOverlapMap x :=
  IsLocalization.Away.lift_eq _ _ _
@[simp] theorem backward_coefficient (x : InfinityAlgebra K) :
    backward (algebraMap (InfinityAlgebra K) (OverlapAlgebra K) x) = infinityToAffine x :=
  IsLocalization.Away.lift_eq _ _ _

private theorem forward_unit : Units.map (forward (K := K)).toMonoidHom (affineCoordinateUnit (K := K)) =
    (infinityCoordinateUnit (K := K))⁻¹ := by
  apply Units.ext
  change forward (algebraMap (AffineAlgebra K) (AffineOverlap K)
    (algebraMap K[X] (AffineAlgebra K) X)) = _
  rw [forward_coefficient, affineOverlapMap_coefficient, eval₂_X]

private theorem backward_unit : Units.map (backward (K := K)).toMonoidHom (infinityCoordinateUnit (K := K)) =
    (affineCoordinateUnit (K := K))⁻¹ := by
  apply Units.ext
  change backward (algebraMap (InfinityAlgebra K) (OverlapAlgebra K)
    (algebraMap K[X] (InfinityAlgebra K) X)) = _
  rw [backward_coefficient, infinityToAffine_coefficient, eval₂_X]

private theorem forward_inverse : forward (↑(affineCoordinateUnit (K := K))⁻¹ : AffineOverlap K) =
    ((infinityCoordinateUnit (K := K)) : OverlapAlgebra K) := by
  have h := congrArg (fun u : (OverlapAlgebra K)ˣ => (↑u⁻¹ : OverlapAlgebra K))
    (forward_unit (K := K))
  simpa using h
private theorem backward_inverse : backward (↑(infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) =
    ((affineCoordinateUnit (K := K)) : AffineOverlap K) := by
  have h := congrArg (fun u : (AffineOverlap K)ˣ => (↑u⁻¹ : AffineOverlap K))
    (backward_unit (K := K))
  simpa using h

private theorem forward_scalar (c : K) : forward (affineScalar c) = infinityScalar c := by
  unfold affineScalar
  simp only [RingHom.comp_apply, forward_coefficient, affineOverlapMap_coefficient, eval₂_C]
private theorem backward_scalar (c : K) : backward (infinityScalar c) = affineScalar c := by
  unfold infinityScalar
  simp only [RingHom.comp_apply, backward_coefficient, infinityToAffine_coefficient, eval₂_C]

private theorem forward_backward : (forward (K := K)).comp backward = RingHom.id _ := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (algebraMap K[X] (InfinityAlgebra K) X))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change forward (backward (infinityScalar c)) = infinityScalar c
      rw [backward_scalar, forward_scalar]
    · change forward (backward ((infinityCoordinateUnit (K := K)) : OverlapAlgebra K)) = (infinityCoordinateUnit (K := K))
      change forward (backward (algebraMap (InfinityAlgebra K) (OverlapAlgebra K)
        (algebraMap K[X] (InfinityAlgebra K) X))) = _
      rw [backward_coefficient, infinityToAffine_coefficient, eval₂_X, forward_inverse]
  · change forward (backward (infinityRoot (K := K))) = infinityRoot
    change forward (backward (algebraMap (InfinityAlgebra K) (OverlapAlgebra K)
      (quadraticKummerGenerator (X - X ^ 3 : K[X])))) = _
    rw [backward_coefficient, infinityToAffine_root, map_mul, map_pow, forward_inverse]
    change _ * forward (algebraMap (AffineAlgebra K) (AffineOverlap K)
      (quadraticKummerGenerator (X ^ 3 - X : K[X]))) = _
    rw [forward_coefficient, affineOverlapMap_root]
    rw [← mul_assoc, ← mul_pow]
    simp

private theorem backward_forward : (backward (K := K)).comp forward = RingHom.id _ := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (algebraMap K[X] (AffineAlgebra K) X))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change backward (forward (affineScalar c)) = affineScalar c
      rw [forward_scalar, backward_scalar]
    · change backward (forward ((affineCoordinateUnit (K := K)) : AffineOverlap K)) = (affineCoordinateUnit (K := K))
      change backward (forward (algebraMap (AffineAlgebra K) (AffineOverlap K)
        (algebraMap K[X] (AffineAlgebra K) X))) = _
      rw [forward_coefficient, affineOverlapMap_coefficient, eval₂_X, backward_inverse]
  · change backward (forward (affineRoot (K := K))) = affineRoot
    change backward (forward (algebraMap (AffineAlgebra K) (AffineOverlap K)
      (quadraticKummerGenerator (X ^ 3 - X : K[X])))) = _
    rw [forward_coefficient, affineOverlapMap_root, map_mul, map_pow, backward_inverse]
    change _ * backward (algebraMap (InfinityAlgebra K) (OverlapAlgebra K)
      (quadraticKummerGenerator (X - X ^ 3 : K[X]))) = _
    rw [backward_coefficient, infinityToAffine_root]
    rw [← mul_assoc, ← mul_pow]
    simp

def reciprocalEquiv : AffineOverlap K ≃+* OverlapAlgebra K where
  toFun := forward
  invFun := backward
  left_inv x := RingHom.congr_fun backward_forward x
  right_inv x := RingHom.congr_fun forward_backward x
  map_mul' := map_mul forward
  map_add' := map_add forward

theorem affineOverlapMap_localization :
    letI := (affineOverlapMap (K := K)).toAlgebra
    IsLocalization.Away (algebraMap K[X] (AffineAlgebra K) X) (OverlapAlgebra K) := by
  have hf : (forward (K := K)).comp (algebraMap (AffineAlgebra K) (AffineOverlap K)) =
      affineOverlapMap := IsLocalization.Away.lift_comp _ _
  rw [← hf]
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (R := AffineAlgebra K) (S := AffineOverlap K) (P := OverlapAlgebra K)
    (Submonoid.powers (algebraMap K[X] (AffineAlgebra K) X)) reciprocalEquiv).mp inferInstance

end Ladic.GaussianReciprocal
