/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymProperModel
import Ladic.LaurentKummerPowerCover

/-! The squaring morphism of the two-chart rational line used for the
Prym double cover, including its map on the reciprocal chart. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Ladic InfinityChart
open scoped LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
variable (k : Type) [Field k] [CharP k 3]

abbrev squarePolynomial : k[X] →ₐ[k] k[X] := aeval (X^2 : k[X])
abbrev squareAffineLine := Spec.map (CommRingCat.ofHom (squarePolynomial k).toRingHom)
private abbrev overlapSquare := Spec.map (CommRingCat.ofHom (laurentPowerRingHom k 2))

private theorem squareCoordinate (sign : ℤ) (hs : sign=1 ∨ sign= -1) :
    (laurentPowerRingHom k 2).comp (eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T sign)) =
      (eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T sign)).comp (squarePolynomial k).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [laurentPowerRingHom, squarePolynomial]
  · change laurentPowerRingHom k 2 ((X : k[X]).eval₂ LaurentPolynomial.C (LaurentPolynomial.T sign)) =
      (aeval (X^2 : k[X]) (X : k[X])).eval₂ LaurentPolynomial.C (LaurentPolynomial.T sign)
    rw [eval₂_X, aeval_X, eval₂_pow, eval₂_X]
    rcases hs with rfl | rfl
    · exact laurentPowerRingHom_variable k 2
    · change LaurentPolynomial.eval₂ LaurentPolynomial.C (laurentPowerVariableUnit k ^ 2) (LaurentPolynomial.T (-(1:ℤ))) = _
      rw [LaurentPolynomial.eval₂_T, zpow_neg, zpow_one, ← inv_pow, Units.val_pow_eq_pow_val]
      rfl

private theorem squares_glue :
    RationalBase.negative (K := k) ≫ squareAffineLine k ≫ RationalBase.affine =
    RationalBase.positive ≫ squareAffineLine k ≫ RationalBase.infinity := by
  have neg : RationalBase.negative (K := k) ≫ squareAffineLine k = overlapSquare k ≫ RationalBase.negative := by
    unfold RationalBase.negative squareAffineLine overlapSquare
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun m : k[X] →+* LaurentPolynomial k => Spec.map (CommRingCat.ofHom m)) (squareCoordinate k (-1) (Or.inr rfl)).symm
  have pos : RationalBase.positive (K := k) ≫ squareAffineLine k = overlapSquare k ≫ RationalBase.positive := by
    unfold RationalBase.positive squareAffineLine overlapSquare
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun m : k[X] →+* LaurentPolynomial k => Spec.map (CommRingCat.ofHom m)) (squareCoordinate k 1 (Or.inl rfl)).symm
  have glued : RationalBase.negative (K := k) ≫ RationalBase.affine = RationalBase.positive ≫ RationalBase.infinity := pushout.condition
  rw [← Category.assoc, neg, Category.assoc, glued, ← Category.assoc, ← pos, Category.assoc]

def squareRationalLine : RationalBase.base (K := k) ⟶ RationalBase.base (K := k) :=
  pushout.desc (squareAffineLine k ≫ RationalBase.affine) (squareAffineLine k ≫ RationalBase.infinity) (squares_glue k)

@[reassoc] theorem affine_squareRationalLine : RationalBase.affine ≫ squareRationalLine k = squareAffineLine k ≫ RationalBase.affine :=
  pushout.inl_desc _ _ _

@[reassoc] theorem infinity_squareRationalLine : RationalBase.infinity ≫ squareRationalLine k = squareAffineLine k ≫ RationalBase.infinity :=
  pushout.inr_desc _ _ _

private theorem squareAffineLine_constants : squareAffineLine k ≫ RationalBase.constants = RationalBase.constants := by
  unfold squareAffineLine RationalBase.constants
  rw [← Spec.map_comp]
  exact congrArg (fun m : k →+* k[X] => Spec.map (CommRingCat.ofHom m))
    (RingHom.ext fun a => (squarePolynomial k).commutes a)

@[reassoc] theorem squareRationalLine_over :
    squareRationalLine k ≫ RationalBase.structureMap = RationalBase.structureMap := by
  apply pushout.hom_ext
  · change RationalBase.affine ≫ squareRationalLine k ≫ RationalBase.structureMap = RationalBase.affine ≫ RationalBase.structureMap
    rw [← Category.assoc, affine_squareRationalLine, Category.assoc, RationalBase.affine_structure, squareAffineLine_constants]
  · change RationalBase.infinity ≫ squareRationalLine k ≫ RationalBase.structureMap = RationalBase.infinity ≫ RationalBase.structureMap
    rw [← Category.assoc, infinity_squareRationalLine, Category.assoc, RationalBase.infinity_structure, squareAffineLine_constants]

end Ree.DefiningField.PrymModel
