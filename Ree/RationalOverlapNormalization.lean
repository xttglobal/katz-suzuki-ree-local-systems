/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartOverlap
public import Ree.RationalInfinityNormalization

@[expose] public noncomputable section

/-! Both normalized chart rings localize to the same integral closure
over k[t,t⁻¹], with all maps preserving elements of the equation field. -/

namespace Ree.RationalEquationField

abbrev overlapBase (n : ℕ) := Ladic.RationalChartOverlap.overlap (LaurentTower.Constants n)

instance overlapInverseLocalization (n : ℕ) :
    IsLocalization.Away (infinityCoordinate n) (overlapBase n) :=
  Ladic.RationalChartOverlap.overlap_inverse_localization (LaurentTower.Constants n)

instance (priority := 2000) overlapFieldAlgebra (n : ℕ) :
    Algebra (overlapBase n) (embeddedField n) :=
  ((algebraMap (Base n) (embeddedField n)).comp (overlapBase n).val.toRingHom).toAlgebra

instance (priority := 2000) overlapFieldSMul (n : ℕ) :
    SMul (overlapBase n) (embeddedField n) := (overlapFieldAlgebra n).toSMul

instance (priority := 2000) overlapFieldModule (n : ℕ) :
    Module (overlapBase n) (embeddedField n) := Algebra.toModule

instance (priority := 2000) overlapFieldTower (n : ℕ) :
    IsScalarTower (overlapBase n) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance (priority := 2000) polynomialOverlapFieldTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (overlapBase n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance (priority := 2000) inverseOverlapFieldTower (n : ℕ) :
    IsScalarTower (infinityBase n) (overlapBase n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

abbrev overlapNormalization (n : ℕ) := integralClosure (overlapBase n) (embeddedField n)

instance (priority := 2000) overlapNormalizationAlgebra (n : ℕ) :
    Algebra (overlapBase n) (overlapNormalization n) := (overlapNormalization n).algebra

instance (priority := 2000) overlapNormalizationSMul (n : ℕ) :
    SMul (overlapBase n) (overlapNormalization n) := (overlapNormalizationAlgebra n).toSMul

instance (priority := 2000) overlapNormalizationModule (n : ℕ) :
    Module (overlapBase n) (overlapNormalization n) := Algebra.toModule

instance polynomialOverlapAlgebra (n : ℕ) :
    Algebra (PolynomialBase n) (overlapNormalization n) :=
  ((algebraMap (overlapBase n) (overlapNormalization n)).comp
    (algebraMap (PolynomialBase n) (overlapBase n))).toAlgebra

instance polynomialOverlapTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (overlapBase n) (overlapNormalization n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance polynomialOverlapNormalizationFieldTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (overlapNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance (priority := 2000) inverseOverlapAlgebra (n : ℕ) :
    Algebra (infinityBase n) (overlapNormalization n) :=
  ((algebraMap (overlapBase n) (overlapNormalization n)).comp
    (algebraMap (infinityBase n) (overlapBase n))).toAlgebra

instance (priority := 2000) inverseOverlapSMul (n : ℕ) :
    SMul (infinityBase n) (overlapNormalization n) := (inverseOverlapAlgebra n).toSMul

instance (priority := 2000) inverseOverlapModule (n : ℕ) :
    Module (infinityBase n) (overlapNormalization n) := Algebra.toModule

instance inverseOverlapTower (n : ℕ) :
    IsScalarTower (infinityBase n) (overlapBase n) (overlapNormalization n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance inverseOverlapNormalizationFieldTower (n : ℕ) :
    IsScalarTower (infinityBase n) (overlapNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

def affineToOverlap (n : ℕ) : affineNormalization n →+* overlapNormalization n where
  toFun x := ⟨x, x.property.tower_top⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def infinityToOverlap (n : ℕ) : infinityNormalization n →+* overlapNormalization n where
  toFun x := ⟨x, x.property.tower_top⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance (priority := 2000) affineOverlapAlgebra (n : ℕ) :
    Algebra (affineNormalization n) (overlapNormalization n) := (affineToOverlap n).toAlgebra

instance (priority := 2000) affineOverlapSMul (n : ℕ) :
    SMul (affineNormalization n) (overlapNormalization n) := (affineOverlapAlgebra n).toSMul

instance (priority := 2000) affineOverlapModule (n : ℕ) :
    Module (affineNormalization n) (overlapNormalization n) := Algebra.toModule

instance affineOverlapFieldTower (n : ℕ) :
    IsScalarTower (affineNormalization n) (overlapNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance polynomialAffineOverlapTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (affineNormalization n) (overlapNormalization n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)

instance (priority := 2000) infinityOverlapAlgebra (n : ℕ) :
    Algebra (infinityNormalization n) (overlapNormalization n) := (infinityToOverlap n).toAlgebra

instance (priority := 2000) infinityOverlapSMul (n : ℕ) :
    SMul (infinityNormalization n) (overlapNormalization n) := (infinityOverlapAlgebra n).toSMul

instance (priority := 2000) infinityOverlapModule (n : ℕ) :
    Module (infinityNormalization n) (overlapNormalization n) := Algebra.toModule

instance infinityOverlapFieldTower (n : ℕ) :
    IsScalarTower (infinityNormalization n) (overlapNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance inverseInfinityOverlapTower (n : ℕ) :
    IsScalarTower (infinityBase n) (infinityNormalization n) (overlapNormalization n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)

instance affineOverlap_localization (n : ℕ) :
    IsLocalization (Algebra.algebraMapSubmonoid (affineNormalization n)
      (Submonoid.powers (Polynomial.X : PolynomialBase n))) (overlapNormalization n) :=
  Ladic.integralClosure_localization (PolynomialBase n) (overlapBase n)
    (affineNormalization n) (overlapNormalization n) (embeddedField n)
    (Submonoid.powers Polynomial.X)

instance infinityOverlap_localization (n : ℕ) :
    IsLocalization (Algebra.algebraMapSubmonoid (infinityNormalization n)
      (Submonoid.powers (infinityCoordinate n))) (overlapNormalization n) :=
  Ladic.integralClosure_localization (infinityBase n) (overlapBase n)
    (infinityNormalization n) (overlapNormalization n) (embeddedField n)
    (Submonoid.powers (infinityCoordinate n))

theorem affineToOverlap_coe (n : ℕ) (x : affineNormalization n) :
    (affineToOverlap n x : embeddedField n) = x := rfl

theorem infinityToOverlap_coe (n : ℕ) (x : infinityNormalization n) :
    (infinityToOverlap n x : embeddedField n) = x := rfl

end Ree.RationalEquationField
