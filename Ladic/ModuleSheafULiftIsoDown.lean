/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleSheafULift

/-! An isomorphism after raising the section universe gives an isomorphism
before raising it. The original restriction maps are retained. -/

@[expose] public noncomputable section
universe u v w t s
namespace Ladic
open CategoryTheory Opposite

variable {C : Type t} [Category.{s} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{v} R}

/-- Lower a section-universe-lifted module-sheaf isomorphism. This
changes neither coefficients nor geometric restriction maps. -/
def moduleSheafULiftIsoDown
    (e : moduleSheafULift.{u,v,w} M ≅ moduleSheafULift.{u,v,w} N) : M ≅ N :=
  (SheafOfModules.fullyFaithfulForget R).preimageIso
    (PresheafOfModules.isoMk
      (fun U =>
        ((ULift.moduleEquiv : ULift.{w} (M.val.obj U) ≃ₗ[R.obj.obj U] M.val.obj U).symm.trans
          (((SheafOfModules.evaluation R U).mapIso e).toLinearEquiv.trans
            (ULift.moduleEquiv : ULift.{w} (N.val.obj U) ≃ₗ[R.obj.obj U] N.val.obj U))).toModuleIso)
      (by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact congrArg ULift.down
          (PresheafOfModules.naturality_apply e.hom.val f (ULift.up x))))

/-- The lowered morphism is exactly the lifted morphism on original
sections, followed by the inverse of the universe lift. -/
theorem moduleSheafULiftIsoDown_hom_apply
    (e : moduleSheafULift.{u,v,w} M ≅ moduleSheafULift.{u,v,w} N)
    (U : Cᵒᵖ) (x : M.val.obj U) :
    (moduleSheafULiftIsoDown e).hom.val.app U x =
      (e.hom.val.app U (ULift.up x)).down := rfl

end Ladic
