/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateQFixedField

/-! Transport the proved Q Galois identification to the identical
coordinate field k(R), retaining its embedding in the equation field. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateQConstantBase_algebra (n : ℕ) : Algebra (Base n) (embeddedField n) :=
  (embeddedField n).toSubalgebra.algebra
local instance coordinateQConstantBase_smul (n : ℕ) : SMul (Base n) (embeddedField n) :=
  (coordinateQConstantBase_algebra n).toSMul
local instance coordinateQConstantBase_module (n : ℕ) : Module (Base n) (embeddedField n) :=
  Algebra.toModule

private theorem equivOfEq_value {k L : Type*} [Field k] [Field L] [Algebra k L]
    {S T : IntermediateField k L} (h : S = T) (x : S) :
    (IntermediateField.equivOfEq h x : L) = (x : L) := rfl

def coordinateRBaseFieldToConstantField (n : ℕ) : coordinateRBaseField n ≃+* coordinateRField n :=
  (IntermediateField.equivOfEq (coordinateRBaseField_restrictScalars n)).toRingEquiv

theorem coordinateRBaseFieldToConstantField_value (n : ℕ) (x : coordinateRBaseField n) :
    (coordinateRBaseFieldToConstantField n x : embeddedField n) = (x : embeddedField n) :=
  equivOfEq_value (coordinateRBaseField_restrictScalars n) x

instance coordinateQ_constantFieldGalois (n : ℕ) :
    IsGaloisGroup (coordinateQSubgroup n) (coordinateRField n) (embeddedField n) :=
  IsGaloisGroup.of_ringEquiv (coordinateQSubgroup n) (coordinateRBaseField n)
    (coordinateRField n) (embeddedField n) (coordinateRBaseFieldToConstantField n)
    (coordinateRBaseFieldToConstantField_value n)

theorem coordinateRField_full_degree (n : ℕ) :
    Module.finrank (coordinateRField n) (embeddedField n) = q n ^ 2 :=
  (IsGaloisGroup.card_eq_finrank (coordinateQSubgroup n)
    (coordinateRField n) (embeddedField n)).symm.trans (coordinateQSubgroup_card n)

end Ree.RationalEquationField
