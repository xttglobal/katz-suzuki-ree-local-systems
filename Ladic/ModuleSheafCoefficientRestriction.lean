/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-! Restriction of coefficient rings in different universes. The section
groups and their restriction maps are unchanged. -/

@[expose] public noncomputable section
universe u v w t s
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type t} [Category.{s} C] {J : GrothendieckTopology C}
  {R : Cᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{v}}

/-- A natural family of coefficient homomorphisms, allowing independent
universes for source and target rings. -/
structure ModuleCoefficientMap (R : Cᵒᵖ ⥤ RingCat.{u})
    (S : Cᵒᵖ ⥤ RingCat.{v}) where
  app (X : Cᵒᵖ) : R.obj X →+* S.obj X
  naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) (r : R.obj X) :
    S.map f (app X r) = app Y (R.map f r)

/-- Change only the coefficient action, preserving sections and maps. -/
def modulePresheafCoefficientRestriction (a : ModuleCoefficientMap R S)
    (M : PresheafOfModules.{w} S) : PresheafOfModules.{w} R where
  obj X := (ModuleCat.restrictScalars (a.app X)).obj (M.obj X)
  map {X Y} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (a.app X)).obj (M.obj X))
    (Y := (ModuleCat.restrictScalars (R.map f).hom).obj
      ((ModuleCat.restrictScalars (a.app Y)).obj (M.obj Y)))
    { toFun := M.map f
      map_add' := (M.map f).hom.map_add
      map_smul' := fun r x =>
        (M.map_smul f (a.app X r) x).trans
          (congrArg (fun c : S.obj Y => c • M.map f x) (a.naturality f r)) }
  map_id X := by
    ext x
    exact congrArg (fun f => f x) (M.map_id X)
  map_comp f g := by
    ext x
    exact M.map_comp_apply f g x

/-- Scalar restriction between sheaves of rings in different universes. -/
def moduleSheafCoefficientRestriction {R : Sheaf J RingCat.{u}}
    {S : Sheaf J RingCat.{v}} (a : ModuleCoefficientMap R.obj S.obj) :
    SheafOfModules.{w} S ⥤ SheafOfModules.{w} R where
  obj M := { val := modulePresheafCoefficientRestriction a M.val
             isSheaf := M.isSheaf }
  map f := { val := {
    app X := (ModuleCat.restrictScalars (a.app X)).map (f.val.app X)
    naturality g := by
      ext x
      exact PresheafOfModules.naturality_apply f.val g x } }

end Ladic
