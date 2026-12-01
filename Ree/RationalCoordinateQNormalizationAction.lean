/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinatePolynomialTower
public import Ree.RationalCoordinateQConstantField

/-! The Q action on the complementary normalization, compatible with the
equation-field action and the finite k[R] integral-closure model. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateQNormalizationBase_algebra (n : ℕ) : Algebra (Base n) (embeddedField n) :=
  (embeddedField n).toSubalgebra.algebra
local instance coordinateQNormalizationBase_smul (n : ℕ) : SMul (Base n) (embeddedField n) :=
  (coordinateQNormalizationBase_algebra n).toSMul
local instance coordinateQNormalizationBase_module (n : ℕ) : Module (Base n) (embeddedField n) :=
  Algebra.toModule

def coordinateQNormalizationActionHom (n : ℕ) :
    coordinateQSubgroup n →* (infinityNormalization n ≃+* infinityNormalization n) where
  toFun g := (infinityIntegralAutomorphism n (borelGaloisEquiv n (g : BorelGroup n))).toRingEquiv
  map_one' := by
    apply RingEquiv.ext
    intro x
    apply Subtype.val_injective
    change borelGaloisEquiv n 1 (x : embeddedField n) = (x : embeddedField n)
    simp
  map_mul' g h := by
    apply RingEquiv.ext
    intro x
    apply Subtype.val_injective
    change borelGaloisEquiv n ((g : BorelGroup n) * (h : BorelGroup n)) (x : embeddedField n) =
      borelGaloisEquiv n (g : BorelGroup n) (borelGaloisEquiv n (h : BorelGroup n) (x : embeddedField n))
    rw [map_mul]
    rfl

instance coordinateQNormalization_action (n : ℕ) :
    MulSemiringAction (coordinateQSubgroup n) (infinityNormalization n) :=
  MulSemiringAction.compHom (infinityNormalization n) (coordinateQNormalizationActionHom n)
instance coordinateQNormalization_smul (n : ℕ) :
    SMul (coordinateQSubgroup n) (infinityNormalization n) :=
  (coordinateQNormalization_action n).toSMul
instance coordinateQNormalization_mulAction (n : ℕ) :
    MulAction (coordinateQSubgroup n) (infinityNormalization n) :=
  (coordinateQNormalization_action n).toMulAction

theorem coordinateQNormalization_smul_value (n : ℕ) (g : coordinateQSubgroup n)
    (x : infinityNormalization n) :
    ((g • x : infinityNormalization n) : embeddedField n) = g • (x : embeddedField n) := by
  change borelGaloisEquiv n (g : BorelGroup n) (x : embeddedField n) =
    matrixFieldAction n (matrixGroupBorel n (g : BorelGroup n)) (x : embeddedField n)
  exact congrArg (fun σ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n =>
    σ (x : embeddedField n)) (matrixFieldAction_borel n (g : BorelGroup n)).symm

instance coordinateQNormalization_actionDistrib (n : ℕ) :
    SMulDistribClass (coordinateQSubgroup n) (infinityNormalization n) (embeddedField n) where
  smul_distrib_smul g x y := by
    change g • ((x : embeddedField n) * y) =
      ((g • x : infinityNormalization n) : embeddedField n) * (g • y)
    rw [smul_mul', coordinateQNormalization_smul_value]

instance coordinateQNormalization_fractionRing (n : ℕ) :
    IsFractionRing (infinityNormalization n) (embeddedField n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension (infinityBase n) (Base n)
    (embeddedField n) (infinityNormalization n)

instance coordinateRPolynomialFieldFull_tower (n : ℕ) :
    IsScalarTower (coordinateRPolynomialRing n) (coordinateRField n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance coordinateQNormalization_galois (n : ℕ) :
    IsGaloisGroup (coordinateQSubgroup n) (coordinateRPolynomialRing n) (infinityNormalization n) :=
  IsGaloisGroup.of_isFractionRing (coordinateQSubgroup n) (coordinateRPolynomialRing n)
    (infinityNormalization n) (coordinateRField n) (embeddedField n)

end Ree.RationalEquationField
