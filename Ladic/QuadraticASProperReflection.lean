/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperCurve
import Ladic.QuadraticKummerDeck
import Mathlib.Tactic

/- Reflection extends directly to the localized infinity chart. Its
concrete reciprocal root formula proves gluing with affine reflection,
producing an automorphism of the same proper Gaussian cover. -/
noncomputable section
namespace Ladic.GaussianProper
universe u
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Ree.InfinityChart
open scoped LaurentPolynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 3]

private theorem specRingHom_commutes {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (d : A →+* A) (s : B →+* B)
    (h : f.comp d = s.comp f) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom d) =
      Spec.map (CommRingCat.ofHom s) ≫ Spec.map (CommRingCat.ofHom f) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) h

private theorem specRingHom_square {A : Type u} [CommRing A]
    (d : A →+* A) (h : d.comp d = RingHom.id A) :
    Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom d) = 𝟙 (Spec (.of A)) := by
  rw [← Spec.map_comp]
  exact (congrArg (fun k => Spec.map (CommRingCat.ofHom k)) h).trans (Spec.map_id _)

private theorem specRingHom_over {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (d : B →+* B) (h : d.comp f = f) :
    Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom f) := by
  rw [← Spec.map_comp]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) h

private theorem deck_root_neg {A : Type*} [CommRing A] [Nontrivial A] (a : A) :
    quadraticKummerDeckEquiv a (-1) (quadraticKummerGenerator a) = -quadraticKummerGenerator a := by
  change quadraticKummerDeck a (-1) (quadraticKummerGenerator a) = _
  rw [quadraticKummerDeck_generator]
  norm_num

def overlapReflectionRing : OverlapAlgebra K →+* OverlapAlgebra K :=
  IsLocalization.Away.lift (algebraMap K[X] (InfinityAlgebra K) X)
    (g := (infinityOverlapMap (K := K)).comp
      (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1)).toRingHom) (by
      change IsUnit (infinityOverlapMap (quadraticKummerDeckEquiv _ (-1)
        (algebraMap K[X] (InfinityAlgebra K) X)))
      rw [AlgEquiv.commutes]
      exact IsLocalization.Away.algebraMap_isUnit _)

@[simp] private theorem overlapReflectionRing_coefficient (x : InfinityAlgebra K) :
    overlapReflectionRing (infinityOverlapMap x) =
      infinityOverlapMap (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1) x) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem overlapReflectionRing_unit :
    Units.map (overlapReflectionRing (K := K)).toMonoidHom
      (GaussianReciprocal.infinityCoordinateUnit (K := K)) = (GaussianReciprocal.infinityCoordinateUnit (K := K)) := by
  apply Units.ext
  change overlapReflectionRing (infinityOverlapMap
    (algebraMap K[X] (InfinityAlgebra K) X)) = _
  rw [overlapReflectionRing_coefficient, AlgEquiv.commutes]
  rfl

private theorem overlapReflectionRing_inverse :
    overlapReflectionRing (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) =
      (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) := by
  have h := congrArg (fun u : (OverlapAlgebra K)ˣ => (↑u⁻¹ : OverlapAlgebra K))
    (overlapReflectionRing_unit (K := K))
  simpa using h

private theorem overlapReflectionRing_scalar (c : K) :
    overlapReflectionRing ((GaussianReciprocal.infinityScalar (K := K)) c) =
      (GaussianReciprocal.infinityScalar (K := K)) c := by
  change overlapReflectionRing (infinityOverlapMap
    (algebraMap K[X] (InfinityAlgebra K) (C c))) = _
  rw [overlapReflectionRing_coefficient, AlgEquiv.commutes]
  rfl

private theorem overlapReflectionRing_root :
    overlapReflectionRing (GaussianReciprocal.infinityRoot (K := K)) =
      -(GaussianReciprocal.infinityRoot (K := K)) := by
  change overlapReflectionRing (infinityOverlapMap
    (quadraticKummerGenerator (X - X ^ 3 : K[X]))) = _
  rw [overlapReflectionRing_coefficient, deck_root_neg, map_neg]
  rfl

theorem infinityOverlap_reflection : (infinityOverlapMap (K := K)).comp
    (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1)).toRingHom =
      (overlapReflectionRing (K := K)).comp infinityOverlapMap :=
  RingHom.ext fun x => (overlapReflectionRing_coefficient x).symm

theorem affineOverlap_reflection : (affineOverlapMap (K := K)).comp
    (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom =
      (overlapReflectionRing (K := K)).comp affineOverlapMap := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change affineOverlapMap (quadraticKummerDeckEquiv _ (-1)
        (algebraMap K[X] (AffineAlgebra K) (C c))) =
        overlapReflectionRing (affineOverlapMap (algebraMap K[X] (AffineAlgebra K) (C c)))
      rw [AlgEquiv.commutes]
      simp only [affineOverlapMap, GaussianReciprocal.affineOverlapMap_coefficient, eval₂_C]
      exact (overlapReflectionRing_scalar c).symm
    · change affineOverlapMap (quadraticKummerDeckEquiv _ (-1)
        (algebraMap K[X] (AffineAlgebra K) X)) =
        overlapReflectionRing (affineOverlapMap (algebraMap K[X] (AffineAlgebra K) X))
      rw [AlgEquiv.commutes]
      simp only [affineOverlapMap, GaussianReciprocal.affineOverlapMap_coefficient, eval₂_X]
      exact overlapReflectionRing_inverse.symm
  · change affineOverlapMap (quadraticKummerDeckEquiv _ (-1)
      (quadraticKummerGenerator (X ^ 3 - X : K[X]))) =
        overlapReflectionRing (affineOverlapMap (quadraticKummerGenerator (X ^ 3 - X : K[X])))
    rw [deck_root_neg, map_neg]
    simp only [affineOverlapMap, GaussianReciprocal.affineOverlapMap_root]
    rw [map_mul, map_pow, overlapReflectionRing_inverse, overlapReflectionRing_root]
    ring

def affineReflection : affine (K := K) ⟶ affine (K := K) :=
  Spec.map (CommRingCat.ofHom (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom)
def infinityReflection : infinity (K := K) ⟶ infinity (K := K) :=
  Spec.map (CommRingCat.ofHom (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1)).toRingHom)
def overlapReflection : overlap (K := K) ⟶ overlap (K := K) :=
  Spec.map (CommRingCat.ofHom overlapReflectionRing)

private theorem toAffine_reflection : toAffine (K := K) ≫ affineReflection =
    overlapReflection ≫ toAffine :=
  specRingHom_commutes (affineOverlapMap (K := K))
    (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom
    overlapReflectionRing affineOverlap_reflection

private theorem toInfinity_reflection : toInfinity (K := K) ≫ infinityReflection =
    overlapReflection ≫ toInfinity :=
  specRingHom_commutes (infinityOverlapMap (K := K))
    (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1)).toRingHom
    overlapReflectionRing infinityOverlap_reflection

private theorem reflection_gluing :
    toAffine (K := K) ≫ (affineReflection ≫ affineInclusion) =
      toInfinity ≫ (infinityReflection ≫ infinityInclusion) := by
  have ha := congrArg (fun f => f ≫ affineInclusion (K := K)) (toAffine_reflection (K := K))
  have hi := congrArg (fun f => f ≫ infinityInclusion (K := K)) (toInfinity_reflection (K := K))
  calc
    _ = overlapReflection ≫ (toAffine ≫ affineInclusion) :=
      (Category.assoc _ _ _).symm.trans (ha.trans (Category.assoc _ _ _))
    _ = overlapReflection ≫ (toInfinity ≫ infinityInclusion) :=
      congrArg (fun f => overlapReflection (K := K) ≫ f)
        (pushout.condition (f := toAffine (K := K)) (g := toInfinity (K := K)))
    _ = _ := (Category.assoc _ _ _).symm.trans (hi.symm.trans (Category.assoc _ _ _))

def reflection : curve (K := K) ⟶ curve (K := K) :=
  pushout.desc (affineReflection ≫ affineInclusion)
    (infinityReflection ≫ infinityInclusion) reflection_gluing

@[simp] theorem affineInclusion_reflection : affineInclusion (K := K) ≫ reflection =
    affineReflection ≫ affineInclusion := pushout.inl_desc _ _ _
@[simp] theorem infinityInclusion_reflection : infinityInclusion (K := K) ≫ reflection =
    infinityReflection ≫ infinityInclusion := pushout.inr_desc _ _ _

private theorem quadraticDeck_square {A : Type*} [CommRing A] [Nontrivial A] (a : A) :
    (quadraticKummerDeckEquiv a (-1)).toRingHom.comp
      (quadraticKummerDeckEquiv a (-1)).toRingHom = RingHom.id _ := by
  have h := quadraticKummerDeck_mul a (-1) (-1)
  simp only [neg_mul_neg, one_mul, quadraticKummerDeck_one] at h
  exact congrArg AlgHom.toRingHom h.symm

private theorem affineReflection_square : affineReflection (K := K) ≫ affineReflection = 𝟙 _ :=
  specRingHom_square (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom
    (quadraticDeck_square _)

private theorem infinityReflection_square : infinityReflection (K := K) ≫ infinityReflection = 𝟙 _ :=
  specRingHom_square (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1)).toRingHom
    (quadraticDeck_square _)

theorem reflection_square : reflection (K := K) ≫ reflection = 𝟙 _ := by
  apply pushout.hom_ext
  · change affineInclusion (K := K) ≫ (_ ≫ _) = affineInclusion ≫ _
    rw [← Category.assoc, affineInclusion_reflection, Category.assoc,
      affineInclusion_reflection, ← Category.assoc, affineReflection_square]
    simp
  · change infinityInclusion (K := K) ≫ (_ ≫ _) = infinityInclusion ≫ _
    rw [← Category.assoc, infinityInclusion_reflection, Category.assoc,
      infinityInclusion_reflection, ← Category.assoc, infinityReflection_square]
    simp

def reflectionAut : Aut (curve (K := K)) where
  hom := reflection
  inv := reflection
  hom_inv_id := reflection_square
  inv_hom_id := reflection_square

private theorem affineReflection_projection : affineReflection (K := K) ≫ affineProjection =
    affineProjection :=
  specRingHom_over (algebraMap K[X] (AffineAlgebra K))
    (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom
    (RingHom.ext (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).commutes)

private theorem infinityReflection_projection : infinityReflection (K := K) ≫ infinityProjection =
    infinityProjection :=
  specRingHom_over (algebraMap K[X] (InfinityAlgebra K))
    (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1)).toRingHom
    (RingHom.ext (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1)).commutes)

theorem reflection_projection : reflection (K := K) ≫ projection = projection := by
  apply pushout.hom_ext
  · change affineInclusion (K := K) ≫ (_ ≫ _) = affineInclusion ≫ _
    rw [← Category.assoc, affineInclusion_reflection, Category.assoc,
      affineInclusion_projection, ← Category.assoc, affineReflection_projection]
  · change infinityInclusion (K := K) ≫ (_ ≫ _) = infinityInclusion ≫ _
    rw [← Category.assoc, infinityInclusion_reflection, Category.assoc,
      infinityInclusion_projection, ← Category.assoc, infinityReflection_projection]

end Ladic.GaussianProper
