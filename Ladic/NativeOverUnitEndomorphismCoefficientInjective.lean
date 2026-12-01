/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverUnitEndomorphismCoordinate

/-! Over-site unit endomorphisms are determined by their original
coefficient on one; no abstract endomorphism replacement. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}}

theorem nativeOverUnitEndomorphismCoefficient_injective (U : X.Opens) :
    Function.Injective (nativeOverUnitEndomorphismCoefficient U) := by
  intro f g hfg
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change Γ(X, V.unop.left) at r
  exact (nativeOverUnitEndomorphismCoefficient_apply U f V.unop r).trans
    ((congrArg (fun c : Γ(X, U) => r * X.presheaf.map V.unop.hom.op c) hfg).trans
      (nativeOverUnitEndomorphismCoefficient_apply U g V.unop r).symm)

end Ladic
