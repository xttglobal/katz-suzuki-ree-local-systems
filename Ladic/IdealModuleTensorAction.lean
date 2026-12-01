/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealSheafModule
public import Ladic.ModuleTensorSections

/-! The ideal-times-module morphism is the tensor of the ideal inclusion with
the identity, followed by the tensor unit. Its pure-tensor formula retains the
original ideal inclusion and scalar action. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules)

def idealModuleTensorAction :
    moduleTensor (R := X.sheaf.obj) (idealSheafModule I) M ⟶ M :=
  moduleTensorMap (idealSheafModuleι I) (𝟙 M) ≫ (moduleTensorLeftUnit M).hom

theorem idealModuleTensorAction_tmul (U : X.Opens)
    (r : Γ(idealSheafModule I, U)) (ω : Γ(M, U)) :
    (idealModuleTensorAction I M).val.app (op U)
      ((moduleTensorUnit (idealSheafModule I) M).app (op U)
        (r ⊗ₜ[Γ(X, U)] ω)) = (show Γ(X, U) from r.val) • ω := by
  have h := congrArg (fun f => f.app (op U))
    (moduleTensorUnit_naturality (idealSheafModuleι I) (𝟙 M))
  have ht := ConcreteCategory.congr_hom h (r ⊗ₜ[Γ(X, U)] ω)
  have hu := congrArg (fun f => f.app (op U)) (moduleTensorUnit_leftUnit M)
  have hut := ConcreteCategory.congr_hom hu
    ((show Γ(X, U) from r.val) ⊗ₜ[Γ(X, U)] ω)
  exact (congrArg ((moduleTensorLeftUnit M).hom.val.app (op U)) ht).trans hut

end Ladic
