/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleUnderlyingOperations
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.Subsheaf

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{max u v}} (M N : SheafOfModules.{max u v} R)

/-- Evaluate a local additive morphism with its module section types. -/
noncomputable def moduleLocalHomApp {U : C}
    (α : (presheafHom M.val.presheaf N.val.presheaf).obj (op U)) (V : Over U) :
    M.val.obj (op V.left) →+ N.val.obj (op V.left) := (α.app (op V)).hom

/-- The scalar compatibility condition for a local additive morphism. -/
def ModuleLocalHomLinear {U : C}
    (α : (presheafHom M.val.presheaf N.val.presheaf).obj (op U)) : Prop :=
  ∀ (V : Over U) (r : R.obj.obj (op V.left)) (x : M.val.obj (op V.left)),
    moduleLocalHomApp M N α V (r • x) = r • moduleLocalHomApp M N α V x

/-- Local module maps form a subpresheaf of the additive internal Hom. -/
noncomputable def moduleHomSubfunctor :
    Subfunctor (presheafHom M.val.presheaf N.val.presheaf) where
  obj _ := {α | ModuleLocalHomLinear M N α}
  map f _ h V r x := h ((Over.map f.unop).obj V) r x

/-- Sections of the module-Hom presheaf are morphisms on the slice site. -/
noncomputable def moduleHomSectionEquiv (U : C) :
    (moduleHomSubfunctor M N).toFunctor.obj (op U) ≃ (M.over U ⟶ N.over U) where
  toFun α := { val := {
    app V := ModuleCat.ofHom {
      toFun := moduleLocalHomApp M N α.val V.unop
      map_add' := (moduleLocalHomApp M N α.val V.unop).map_add
      map_smul' := α.property V.unop }
    naturality := by
      intro V W f
      ext x
      exact congrArg (fun t => t x) (α.val.naturality f) } }
  invFun f := ⟨((SheafOfModules.toSheaf (R.over U)).map f).hom,
    fun V r x => (f.val.app (op V)).hom.map_smul r x⟩
  left_inv α := by
    apply Subtype.ext
    apply NatTrans.ext
    funext V
    ext x
    rfl
  right_inv f := by
    apply SheafOfModules.hom_ext
    ext V x
    rfl

end Ladic
