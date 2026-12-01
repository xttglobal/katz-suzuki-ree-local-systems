/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Module.ULift

/-! Raising the section universe of a module sheaf. Coefficients and
restriction maps are retained, and sheafhood is proved by the standard
ULift functor on abelian groups. -/

@[expose] public noncomputable section
universe u v w t s
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type t} [Category.{s} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}

/-- The lifted module presheaf, with its original semilinear maps. -/
def modulePresheafULift (M : PresheafOfModules.{v} R.obj) :
    PresheafOfModules.{max v w} R.obj := by
  let A := M.presheaf ⋙ AddCommGrpCat.uliftFunctor.{w}
  letI : ∀ U, Module (R.obj.obj U) (A.obj U) :=
    fun U => inferInstanceAs (Module (R.obj.obj U) (ULift.{w} (M.obj U)))
  refine PresheafOfModules.ofPresheaf A ?_
  intro U V f r x
  apply ULift.ext
  exact M.map_smul f r x.down

def moduleSheafULift (M : SheafOfModules.{v} R) : SheafOfModules.{max v w} R where
  val := modulePresheafULift.{u,v,w} M.val
  isSheaf := Presheaf.isSheaf_comp_of_isSheaf J M.val.presheaf
    AddCommGrpCat.uliftFunctor.{w} M.isSheaf

/-- Universe lift as a functor on module sheaves. -/
def moduleSheafULiftFunctor (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{v} R ⥤ SheafOfModules.{max v w} R where
  obj := moduleSheafULift.{u,v,w}
  map {A B} f := { val := {
    app U := ModuleCat.ofHom
      (X := (moduleSheafULift.{u,v,w} A).val.obj U)
      (Y := (moduleSheafULift.{u,v,w} B).val.obj U) {
      toFun := fun x => ULift.up (f.val.app U x.down)
      map_add' := fun x y => by
        apply ULift.ext
        exact (f.val.app U).hom.map_add x.down y.down
      map_smul' := fun r x => by
        apply ULift.ext
        exact (f.val.app U).hom.map_smul r x.down }
    naturality {U V} g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply ULift.ext
      exact PresheafOfModules.naturality_apply f.val g x.down } }
  map_id M := by ext U x; rfl
  map_comp f g := by ext U x; rfl

/-- The section restrictions are just lifted original restrictions. -/
theorem moduleSheafULift_map (M : SheafOfModules.{v} R) {U V : Cᵒᵖ}
    (f : U ⟶ V) (x : (moduleSheafULift.{u,v,w} M).val.obj U) :
    (moduleSheafULift.{u,v,w} M).val.map f x = ULift.up (M.val.map f x.down) := rfl

end Ladic
