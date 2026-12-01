/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealModuleTensorAction

/-! The multiplication morphism from ideal-module tensors to the
structure module, retaining both ideal inclusions. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def nativeIdealTensorMultiply {X : Scheme.{u}} (I J : X.IdealSheafData) :
    moduleTensor (R := X.sheaf.obj) (idealSheafModule I) (idealSheafModule J) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  idealModuleTensorAction I (idealSheafModule J) ≫ idealSheafModuleι J

theorem nativeIdealTensorMultiply_tmul {X : Scheme.{u}} (I J : X.IdealSheafData)
    (U : X.Opens) (r : Γ(idealSheafModule I, U)) (s : Γ(idealSheafModule J, U)) :
    (nativeIdealTensorMultiply I J).val.app (op U)
      ((moduleTensorUnit (idealSheafModule I) (idealSheafModule J)).app (op U)
        (r ⊗ₜ[Γ(X, U)] s)) =
      @Mul.mul Γ(X, U) inferInstance r.val s.val := by
  exact congrArg Subtype.val (idealModuleTensorAction_tmul I (idealSheafModule J) U r s)

end Ladic
