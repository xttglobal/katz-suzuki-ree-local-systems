/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateQUnramified

/-! The lower quotient field embeds into k(R), compatibly with k[S], k[R]
and the full equation field. The lower polynomial ring is the finite
integral closure in this intermediate fraction field. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateLowerBaseFull_algebra (n : ℕ) : Algebra (Base n) (embeddedField n) :=
  (embeddedField n).toSubalgebra.algebra
local instance coordinateLowerBaseFull_smul (n : ℕ) : SMul (Base n) (embeddedField n) :=
  (coordinateLowerBaseFull_algebra n).toSMul
local instance coordinateLowerBaseFull_module (n : ℕ) : Module (Base n) (embeddedField n) :=
  Algebra.toModule

theorem coordinateR_contains_base (n : ℕ) (a : Base n) :
    algebraMap (Base n) (embeddedField n) a ∈ coordinateRField n := by
  rw [← coordinateRBaseField_restrictScalars]
  exact (coordinateRBaseField n).algebraMap_mem a

def coordinateRBaseEmbedding (n : ℕ) : Base n →+* coordinateRField n where
  toFun a := ⟨algebraMap (Base n) (embeddedField n) a, coordinateR_contains_base n a⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem coordinateRBaseEmbedding_value (n : ℕ) (a : Base n) :
    (coordinateRBaseEmbedding n a : embeddedField n) =
      algebraMap (Base n) (embeddedField n) a := rfl

instance coordinateLowerBase_algebra (n : ℕ) : Algebra (Base n) (coordinateRField n) :=
  (coordinateRBaseEmbedding n).toAlgebra
instance coordinateLowerBase_smul (n : ℕ) : SMul (Base n) (coordinateRField n) :=
  (coordinateLowerBase_algebra n).toSMul
instance coordinateLowerBase_module (n : ℕ) : Module (Base n) (coordinateRField n) := Algebra.toModule

instance coordinateLowerBaseFull_tower (n : ℕ) :
    IsScalarTower (Base n) (coordinateRField n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (coordinateRBaseEmbedding_value n)

instance coordinateLowerInfinity_algebra (n : ℕ) :
    Algebra (infinityBase n) (coordinateRField n) :=
  ((coordinateRBaseEmbedding n).comp (algebraMap (infinityBase n) (Base n))).toAlgebra
instance coordinateLowerInfinity_smul (n : ℕ) :
    SMul (infinityBase n) (coordinateRField n) := (coordinateLowerInfinity_algebra n).toSMul
instance coordinateLowerInfinity_module (n : ℕ) :
    Module (infinityBase n) (coordinateRField n) := Algebra.toModule

instance coordinateLowerInfinityBase_tower (n : ℕ) :
    IsScalarTower (infinityBase n) (Base n) (coordinateRField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance coordinateLowerInfinityFull_tower (n : ℕ) :
    IsScalarTower (infinityBase n) (coordinateRField n) (embeddedField n) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact coordinateRBaseEmbedding_value n (a : Base n)

instance coordinateLowerPolynomialField_tower (n : ℕ) :
    IsScalarTower (infinityBase n) (coordinateRPolynomialRing n) (coordinateRField n) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  apply Subtype.val_injective
  change (coordinateRBaseEmbedding n (a : Base n) : embeddedField n) =
    (coordinateRLowerMap n a : embeddedField n)
  exact (coordinateRBaseEmbedding_value n (a : Base n)).trans (coordinateRLowerMap_value n a).symm

instance coordinateLowerField_separable (n : ℕ) :
    Algebra.IsSeparable (Base n) (coordinateRField n) := by
  letI : Algebra.IsSeparable (Base n) (embeddedField n) :=
    (IsGaloisGroup.isGalois (BorelGroup n) (Base n) (embeddedField n)).to_isSeparable
  exact Algebra.isSeparable_tower_bot_of_isSeparable (Base n) (coordinateRField n) (embeddedField n)

instance coordinateLowerField_finite (n : ℕ) : Module.Finite (Base n) (coordinateRField n) :=
  Module.Finite.of_injective (IsScalarTower.toAlgHom (Base n) (coordinateRField n)
    (embeddedField n)).toLinearMap (algebraMap (coordinateRField n) (embeddedField n)).injective

instance coordinateLowerPolynomial_integralClosure (n : ℕ) :
    IsIntegralClosure (coordinateRPolynomialRing n) (infinityBase n) (coordinateRField n) :=
  IsIntegralClosure.of_isIntegrallyClosed (coordinateRPolynomialRing n) (infinityBase n)
    (coordinateRField n)

instance coordinateLowerPolynomial_finite (n : ℕ) :
    Module.Finite (infinityBase n) (coordinateRPolynomialRing n) :=
  IsIntegralClosure.finite (infinityBase n) (Base n) (coordinateRField n) (coordinateRPolynomialRing n)

end Ree.RationalEquationField
