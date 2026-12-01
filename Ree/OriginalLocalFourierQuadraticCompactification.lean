/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeRationalBase
public import Ree.ReeFullTensorDescent

/-! The local Fourier substitution W=x²/s extends to the proper
reciprocal-chart rational base. Both charts and the constant-field
structure are retained, providing the geometric quadratic compactification
used in the proper negative-cohomology comparison. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalFourierQuadraticAffineRingHom (s : Kˣ) : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom C (C (↑s⁻¹ : K) * X ^ 2)

def originalFourierQuadraticInfinityRingHom (s : Kˣ) : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom C (C (s : K) * X ^ 2)

def originalFourierQuadraticOverlapRingHom (s : Kˣ) : K[T;T⁻¹] →+* K[T;T⁻¹] :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (laurentConstantUnit s * multiplicativeCoordinate K ^ 2)

theorem originalFourierQuadraticAffineOverlap (s : Kˣ) :
    oppositeCoordinate.comp (originalFourierQuadraticAffineRingHom s) =
      (originalFourierQuadraticOverlapRingHom s).comp oppositeCoordinate := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, originalFourierQuadraticAffineRingHom,
      originalFourierQuadraticOverlapRingHom, oppositeCoordinate,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, LaurentPolynomial.eval₂_C]
  · simp [RingHom.comp_apply, originalFourierQuadraticAffineRingHom,
      originalFourierQuadraticOverlapRingHom, oppositeCoordinate,
      laurentConstantUnit, multiplicativeCoordinate]

theorem originalFourierQuadraticInfinityOverlap (s : Kˣ) :
    laurentCoordinate.comp (originalFourierQuadraticInfinityRingHom s) =
      (originalFourierQuadraticOverlapRingHom s).comp laurentCoordinate := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, originalFourierQuadraticInfinityRingHom,
      originalFourierQuadraticOverlapRingHom, laurentCoordinate,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, LaurentPolynomial.eval₂_C]
  · simp [RingHom.comp_apply, originalFourierQuadraticInfinityRingHom,
      originalFourierQuadraticOverlapRingHom, laurentCoordinate,
      laurentConstantUnit, multiplicativeCoordinate]

def originalFourierQuadraticAffineMap (s : Kˣ) :
    Spec (.of K[X]) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (originalFourierQuadraticAffineRingHom s))

def originalFourierQuadraticInfinityMap (s : Kˣ) :
    Spec (.of K[X]) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (originalFourierQuadraticInfinityRingHom s))

theorem originalFourierQuadraticChartsCompatible (s : Kˣ) :
    RationalBase.negative ≫ originalFourierQuadraticAffineMap s ≫ RationalBase.affine =
      RationalBase.positive ≫ originalFourierQuadraticInfinityMap s ≫
        RationalBase.infinity := by
  let t := Spec.map (CommRingCat.ofHom (originalFourierQuadraticOverlapRingHom s))
  have ha : RationalBase.negative ≫ originalFourierQuadraticAffineMap s =
      t ≫ RationalBase.negative := by
    change Spec.map (CommRingCat.ofHom oppositeCoordinate) ≫
        Spec.map (CommRingCat.ofHom (originalFourierQuadraticAffineRingHom s)) =
      Spec.map (CommRingCat.ofHom (originalFourierQuadraticOverlapRingHom s)) ≫
        Spec.map (CommRingCat.ofHom oppositeCoordinate)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f : CommRingCat.of K[X] ⟶ CommRingCat.of K[T;T⁻¹] => Spec.map f)
      (CommRingCat.hom_ext (originalFourierQuadraticAffineOverlap s))
  have hi : RationalBase.positive ≫ originalFourierQuadraticInfinityMap s =
      t ≫ RationalBase.positive := by
    change Spec.map (CommRingCat.ofHom laurentCoordinate) ≫
        Spec.map (CommRingCat.ofHom (originalFourierQuadraticInfinityRingHom s)) =
      Spec.map (CommRingCat.ofHom (originalFourierQuadraticOverlapRingHom s)) ≫
        Spec.map (CommRingCat.ofHom laurentCoordinate)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f : CommRingCat.of K[X] ⟶ CommRingCat.of K[T;T⁻¹] => Spec.map f)
      (CommRingCat.hom_ext (originalFourierQuadraticInfinityOverlap s))
  calc
    _ = (t ≫ RationalBase.negative) ≫ RationalBase.affine := by
      rw [← Category.assoc, ha]
    _ = t ≫ (RationalBase.negative ≫ RationalBase.affine) := Category.assoc _ _ _
    _ = t ≫ (RationalBase.positive ≫ RationalBase.infinity) :=
      congrArg (fun f => t ≫ f) (pushout.condition (f := RationalBase.negative)
        (g := RationalBase.positive))
    _ = (t ≫ RationalBase.positive) ≫ RationalBase.infinity := (Category.assoc _ _ _).symm
    _ = _ := by rw [← hi, Category.assoc]

def originalFourierQuadraticCompactification (s : Kˣ) :
    RationalBase.base (K := K) ⟶ RationalBase.base (K := K) :=
  pushout.desc (originalFourierQuadraticAffineMap s ≫ RationalBase.affine)
    (originalFourierQuadraticInfinityMap s ≫ RationalBase.infinity)
    (originalFourierQuadraticChartsCompatible s)

@[simp] theorem originalFourierQuadraticCompactification_affine (s : Kˣ) :
    RationalBase.affine ≫ originalFourierQuadraticCompactification s =
      originalFourierQuadraticAffineMap s ≫ RationalBase.affine :=
  pushout.inl_desc _ _ _

@[simp] theorem originalFourierQuadraticCompactification_infinity (s : Kˣ) :
    RationalBase.infinity ≫ originalFourierQuadraticCompactification s =
      originalFourierQuadraticInfinityMap s ≫ RationalBase.infinity :=
  pushout.inr_desc _ _ _

theorem originalFourierQuadraticCompactification_constants (s : Kˣ) :
    originalFourierQuadraticCompactification s ≫ RationalBase.structureMap =
      RationalBase.structureMap (K := K) := by
  apply pushout.hom_ext
  · change RationalBase.affine (K := K) ≫
      originalFourierQuadraticCompactification s ≫ RationalBase.structureMap =
        RationalBase.affine (K := K) ≫ RationalBase.structureMap
    rw [← Category.assoc, originalFourierQuadraticCompactification_affine,
      Category.assoc, RationalBase.affine_structure]
    change Spec.map (CommRingCat.ofHom (originalFourierQuadraticAffineRingHom s)) ≫
      Spec.map (CommRingCat.ofHom C) = Spec.map (CommRingCat.ofHom C)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change Polynomial.eval₂ (C : K →+* K[X]) (C (↑s⁻¹ : K) * X ^ 2) (C a) = C a
    exact Polynomial.eval₂_C C (C (↑s⁻¹ : K) * X ^ 2)
  · change RationalBase.infinity (K := K) ≫
      originalFourierQuadraticCompactification s ≫ RationalBase.structureMap =
        RationalBase.infinity (K := K) ≫ RationalBase.structureMap
    rw [← Category.assoc, originalFourierQuadraticCompactification_infinity,
      Category.assoc, RationalBase.infinity_structure]
    change Spec.map (CommRingCat.ofHom (originalFourierQuadraticInfinityRingHom s)) ≫
      Spec.map (CommRingCat.ofHom C) = Spec.map (CommRingCat.ofHom C)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change Polynomial.eval₂ (C : K →+* K[X]) (C (s : K) * X ^ 2) (C a) = C a
    exact Polynomial.eval₂_C C (C (s : K) * X ^ 2)

end Ree.InfinityChart
