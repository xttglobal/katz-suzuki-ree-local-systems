/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicDeckNormProjection
import Ree.OriginalLocalFourierQuadraticProperFinite

/-! The same original proper cubic curve maps finitely to the proper
original Fourier coordinate W=x²/s. Reflection and every cubic deck map
preserve this map, on both charts and on the glued proper curve. -/

noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem squareSubstitutionFixed {A : Type} [CommRing A]
    (f : K[X] →+* A) (a : A →+* A) (c : K)
    (hc : ∀ k, a (f (C k)) = f (C k)) (hx : a (f X) = -f X) :
    a.comp (f.comp (eval₂RingHom C (C c * X ^ 2))) =
      f.comp (eval₂RingHom C (C c * X ^ 2)) := by
  apply Polynomial.ringHom_ext
  · intro k
    simpa only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C] using hc k
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X,
      map_mul, map_pow, hc, hx, neg_sq]

theorem originalFourierProperAffineReflection_ring (n : ℕ) (s : Kˣ) :
    (quadraticLocalCurveReflection n (s : K)).toRingHom.comp
      ((algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K))).comp
        (originalFourierQuadraticAffineRingHom s)) =
      (algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K))).comp
        (originalFourierQuadraticAffineRingHom s) := by
  apply squareSubstitutionFixed
  · intro k
    change quadraticLocalCurveReflection n (s : K)
        (algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K)) (C k)) =
      algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K)) (C k)
    exact (quadraticLocalCurveReflection_base n (s : K) (C k)).trans
      (congrArg (algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K))) (C_comp (a := k) (p := -X)))
  · exact quadraticLocalCurveReflection_X n (s : K)

theorem originalFourierProperInfinityReflection_ring (n : ℕ) (s : Kˣ) :
    (infinityReflection n (s : K) s.ne_zero).toRingHom.comp
      ((algebraMap K[X] (CoordinateAlgebra n (s : K))).comp
        (originalFourierQuadraticInfinityRingHom s)) =
      (algebraMap K[X] (CoordinateAlgebra n (s : K))).comp
        (originalFourierQuadraticInfinityRingHom s) := by
  apply squareSubstitutionFixed
  · intro k
    change infinityReflection n (s : K) s.ne_zero
        (algebraMap K (CoordinateAlgebra n (s : K)) k) =
      algebraMap K (CoordinateAlgebra n (s : K)) k
    exact (infinityReflection n (s : K) s.ne_zero).commutes k
  · exact infinityReflection_U n (s : K) s.ne_zero

private theorem affineReflection_fourierMap (n : ℕ) (s : Kˣ) :
    (specIso (quadraticLocalCurveReflection n (s : K))).hom ≫
      quadraticLocalCurveProjection n (s : K) ≫ originalFourierQuadraticAffineMap s =
    quadraticLocalCurveProjection n (s : K) ≫ originalFourierQuadraticAffineMap s := by
  change Spec.map (CommRingCat.ofHom
      (quadraticLocalCurveReflection n (s : K)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K)))) ≫
      Spec.map (CommRingCat.ofHom (originalFourierQuadraticAffineRingHom s)) =
    Spec.map (CommRingCat.ofHom (algebraMap K[X] (QuadraticLocalCurveAlgebra n (s : K)))) ≫
      Spec.map (CommRingCat.ofHom (originalFourierQuadraticAffineRingHom s))
  simp only [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact originalFourierProperAffineReflection_ring n s

private theorem infinityReflection_fourierMap (n : ℕ) (s : Kˣ) :
    (specIso (infinityReflection n (s : K) s.ne_zero)).hom ≫
      projection n (s : K) ≫ originalFourierQuadraticInfinityMap s =
    projection n (s : K) ≫ originalFourierQuadraticInfinityMap s := by
  change Spec.map (CommRingCat.ofHom
      (infinityReflection n (s : K) s.ne_zero).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n (s : K)))) ≫
      Spec.map (CommRingCat.ofHom (originalFourierQuadraticInfinityRingHom s)) =
    Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n (s : K)))) ≫
      Spec.map (CommRingCat.ofHom (originalFourierQuadraticInfinityRingHom s))
  simp only [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact originalFourierProperInfinityReflection_ring n s

def originalFourierProperCubicDoubleMap (n : ℕ) (s : Kˣ) :
    gluedCurve n (s : K) s.ne_zero ⟶ RationalBase.base (K := K) :=
  cubicMap n (s : K) s.ne_zero ≫ originalFourierQuadraticCompactification s

instance originalFourierProperCubicDoubleMap_finite (n : ℕ) (s : Kˣ) :
    IsFinite (originalFourierProperCubicDoubleMap n s) := by
  unfold originalFourierProperCubicDoubleMap
  infer_instance

private theorem doubleMap_affine (n : ℕ) (s : Kˣ) :
    affineInclusion n (s : K) s.ne_zero ≫ originalFourierProperCubicDoubleMap n s =
      (quadraticLocalCurveProjection n (s : K) ≫ originalFourierQuadraticAffineMap s) ≫
        RationalBase.affine := by
  unfold originalFourierProperCubicDoubleMap
  rw [← Category.assoc, affineInclusion_cubicMap, Category.assoc,
    originalFourierQuadraticCompactification_affine, ← Category.assoc]

private theorem doubleMap_infinity (n : ℕ) (s : Kˣ) :
    infinityInclusion n (s : K) s.ne_zero ≫ originalFourierProperCubicDoubleMap n s =
      (projection n (s : K) ≫ originalFourierQuadraticInfinityMap s) ≫
        RationalBase.infinity := by
  unfold originalFourierProperCubicDoubleMap
  rw [← Category.assoc, infinityInclusion_cubicMap, Category.assoc,
    originalFourierQuadraticCompactification_infinity, ← Category.assoc]

theorem originalFourierGlobalReflection_over_doubleMap (n : ℕ) (s : Kˣ) :
    (globalReflectionIso n (s : K) s.ne_zero).hom ≫
      originalFourierProperCubicDoubleMap n s = originalFourierProperCubicDoubleMap n s := by
  apply pushout.hom_ext
  · change affineInclusion n (s : K) s.ne_zero ≫ (_ ≫ _) =
      affineInclusion n (s : K) s.ne_zero ≫ _
    calc
      _ = (affineInclusion n (s : K) s.ne_zero ≫
          (globalReflectionIso n (s : K) s.ne_zero).hom) ≫
          originalFourierProperCubicDoubleMap n s := (Category.assoc _ _ _).symm
      _ = (specIso (quadraticLocalCurveReflection n (s : K))).hom ≫
          (affineInclusion n (s : K) s.ne_zero ≫ originalFourierProperCubicDoubleMap n s) := by
        rw [globalReflectionIso_affine, Category.assoc]
      _ = (specIso (quadraticLocalCurveReflection n (s : K))).hom ≫
          ((quadraticLocalCurveProjection n (s : K) ≫ originalFourierQuadraticAffineMap s) ≫
            RationalBase.affine) := congrArg _ (doubleMap_affine n s)
      _ = ((specIso (quadraticLocalCurveReflection n (s : K))).hom ≫
          quadraticLocalCurveProjection n (s : K) ≫ originalFourierQuadraticAffineMap s) ≫
            RationalBase.affine := by simp only [Category.assoc]
      _ = (quadraticLocalCurveProjection n (s : K) ≫ originalFourierQuadraticAffineMap s) ≫
            RationalBase.affine := congrArg (fun f => f ≫ RationalBase.affine)
              (affineReflection_fourierMap n s)
      _ = _ := (doubleMap_affine n s).symm
  · change infinityInclusion n (s : K) s.ne_zero ≫ (_ ≫ _) =
      infinityInclusion n (s : K) s.ne_zero ≫ _
    calc
      _ = (infinityInclusion n (s : K) s.ne_zero ≫
          (globalReflectionIso n (s : K) s.ne_zero).hom) ≫
          originalFourierProperCubicDoubleMap n s := (Category.assoc _ _ _).symm
      _ = (specIso (infinityReflection n (s : K) s.ne_zero)).hom ≫
          (infinityInclusion n (s : K) s.ne_zero ≫ originalFourierProperCubicDoubleMap n s) := by
        rw [globalReflectionIso_infinity, Category.assoc]
      _ = (specIso (infinityReflection n (s : K) s.ne_zero)).hom ≫
          ((projection n (s : K) ≫ originalFourierQuadraticInfinityMap s) ≫
            RationalBase.infinity) := congrArg _ (doubleMap_infinity n s)
      _ = ((specIso (infinityReflection n (s : K) s.ne_zero)).hom ≫
          projection n (s : K) ≫ originalFourierQuadraticInfinityMap s) ≫
            RationalBase.infinity := by simp only [Category.assoc]
      _ = (projection n (s : K) ≫ originalFourierQuadraticInfinityMap s) ≫
            RationalBase.infinity := congrArg (fun f => f ≫ RationalBase.infinity)
              (infinityReflection_fourierMap n s)
      _ = _ := (doubleMap_infinity n s).symm

theorem originalFourierGlobalCubicDeck_over_doubleMap (n : ℕ) (s : Kˣ) (c : ZMod 3) :
    (globalCubicIso n (s : K) s.ne_zero c).hom ≫
      originalFourierProperCubicDoubleMap n s = originalFourierProperCubicDoubleMap n s := by
  unfold originalFourierProperCubicDoubleMap
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫ originalFourierQuadraticCompactification s)
      (originalGlobalCubicDeck_over_cubicMap n (s : K) s.ne_zero c))

end Ree.InfinityChart
