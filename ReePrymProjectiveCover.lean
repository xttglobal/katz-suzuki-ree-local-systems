/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrymRationalSquareFinite
import NormalizedCurveSquareMap
import ReePrymDoubleCover
import Mathlib.Algebra.Polynomial.Expand

/-! The morphism between the proper Prym models. On the function field
it sends the abscissa to its square and preserves the cubic generator. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open AlgebraicGeometry CategoryTheory Polynomial Ladic InfinityChart
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable (k : Type) [Field k] [CharP k 3]
local notation "Q" => RatFunc k
local notation "Pol" => k[X]
private abbrev squareToField := (algebraMap Pol Q).comp (squarePolynomial k).toRingHom
private theorem squareToField_injective : Function.Injective (squareToField k) :=
  (IsFractionRing.injective Pol Q).comp (Polynomial.expand_injective (R := k) (by decide : 0 < 2))

def squareRationalFunction : Q →+* Q := IsFractionRing.lift (squareToField_injective k)

theorem squareRationalFunction_polynomial (p : k[X]) :
    squareRationalFunction k (algebraMap Pol Q p) = algebraMap Pol Q (p.comp (X^2)) :=
  IsFractionRing.lift_algebraMap (squareToField_injective k) p

variable (f : k[X])
local notation "F" => prymCubicField f
local notation "G" => prymCubicField (f.comp (X^2))
local notation "squareCoeff" => (algebraMap Q G).comp (squareRationalFunction k)

def prymSquareFieldMap : F →+* G :=
  AdjoinRoot.lift (squareCoeff) (primeASGenerator 3 (algebraMap Pol Q (f.comp (X^2)))) (by
    rw [primeASPolynomial_eval₂, primeASGenerator_equation, sub_eq_zero]
    change _ = algebraMap Q G (squareRationalFunction k (algebraMap Pol Q f))
    rw [squareRationalFunction_polynomial])

theorem prymSquareFieldMap_polynomial (p : Pol) :
    prymSquareFieldMap k f (algebraMap Q F (algebraMap Pol Q p)) =
      algebraMap Q G (algebraMap Pol Q (p.comp (X^2))) := by
  unfold prymSquareFieldMap
  rw [show algebraMap Q F = AdjoinRoot.of (primeASPolynomial 3 (algebraMap Pol Q f)) from rfl, AdjoinRoot.lift_of]
  exact congrArg (algebraMap Q G) (squareRationalFunction_polynomial k p)

theorem prymSquareFieldMap_root :
    prymSquareFieldMap k f (primeASGenerator 3 (algebraMap Pol Q f)) =
      primeASGenerator 3 (algebraMap Pol Q (f.comp (X^2))) := AdjoinRoot.lift_root _

private abbrev genericSquare := Spec.map (CommRingCat.ofHom (prymSquareFieldMap k f))

private theorem genericSquare_over :
    genericSquare k f ≫ genericMorphism k F = genericMorphism k G ≫ squareRationalLine k := by
  unfold genericMorphism genericPoint
  simp only [Category.assoc, affine_squareRationalLine]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ ≫ RationalBase.affine =
    Spec.map _ ≫ Spec.map _ ≫ Spec.map _ ≫ RationalBase.affine
  simp only [← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun m : k[X] →+* G => Spec.map (CommRingCat.ofHom m) ≫ RationalBase.affine)
  exact RingHom.ext (prymSquareFieldMap_polynomial k f)

def prymCompactCover : compactCurve k G ⟶ compactCurve k F :=
  Katz.NormalizedCurve.mapSquare (genericMorphism k G) (genericMorphism k F)
    (genericSquare k f) (squareRationalLine k) (genericSquare_over k f)

@[reassoc] theorem prymCompactCover_generic :
    (genericMorphism k G).toNormalization ≫ prymCompactCover k f =
      genericSquare k f ≫ (genericMorphism k F).toNormalization :=
  Katz.NormalizedCurve.mapSquare_generic ..

@[reassoc] theorem prymCompactCover_over :
    prymCompactCover k f ≫ cover k F = cover k G ≫ squareRationalLine k :=
  Katz.NormalizedCurve.mapSquare_base ..

@[reassoc] theorem prymCompactCover_over_constants :
    prymCompactCover k f ≫ cover k F ≫ RationalBase.structureMap = cover k G ≫ RationalBase.structureMap := by
  rw [← Category.assoc, prymCompactCover_over, Category.assoc, squareRationalLine_over]

theorem prymCompactCover_proper (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    IsProper (prymCompactCover k f) := by
  have pos' : 0 < (f.comp (X^2)).natDegree := by rw [natDegree_comp, natDegree_X_pow]; omega
  have prime' : ¬3 ∣ (f.comp (X^2)).natDegree := by
    rw [natDegree_comp, natDegree_X_pow]
    exact fun h => ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h).elim prime (by decide)
  letI : IsProper (cover k F ≫ RationalBase.structureMap) := (primeToDegree_proper k f pos prime).2
  letI : IsProper (cover k G ≫ RationalBase.structureMap) := (primeToDegree_proper k (f.comp (X^2)) pos' prime').2
  letI : IsProper (prymCompactCover k f ≫ cover k F ≫ RationalBase.structureMap) := by
    rw [prymCompactCover_over_constants]; infer_instance
  exact IsProper.of_comp (prymCompactCover k f) (cover k F ≫ RationalBase.structureMap)

theorem prymCompactCover_finite (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    IsFinite (prymCompactCover k f) := by
  have pos' : 0 < (f.comp (X^2)).natDegree := by rw [natDegree_comp, natDegree_X_pow]; omega
  have prime' : ¬3 ∣ (f.comp (X^2)).natDegree := by
    rw [natDegree_comp, natDegree_X_pow]
    exact fun h => ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h).elim prime (by decide)
  letI : IsFinite (cover k F) := (primeToDegree_proper k f pos prime).1
  letI : IsFinite (cover k G) := (primeToDegree_proper k (f.comp (X^2)) pos' prime').1
  letI := squareRationalLine_finite k
  letI : IsFinite (prymCompactCover k f ≫ cover k F) := by rw [prymCompactCover_over]; infer_instance
  exact IsFinite.of_comp (prymCompactCover k f) (cover k F)

end Ree.DefiningField.PrymModel
