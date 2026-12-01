/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Module.Shrink

/-! Pointwise small module sheaves have a smaller-universe realization. The
comparison preserves the restriction maps and module structures. -/

@[expose] public noncomputable section
universe u v w t s
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type t} [Category.{s} C] {J : GrothendieckTopology C}
  {R : Cᵒᵖ ⥤ RingCat.{u}}

/-- Shrink section modules, conjugating their restriction maps. -/
def smallModulePresheaf (M : PresheafOfModules.{v} R)
    [∀ X, Small.{w} (M.obj X)] : PresheafOfModules.{w} R where
  obj X := ModuleCat.of (R.obj X) (Shrink.{w} (M.obj X))
  map {X Y} f := ModuleCat.ofHom
    (X := ModuleCat.of (R.obj X) (Shrink.{w} (M.obj X)))
    (Y := (ModuleCat.restrictScalars (R.map f).hom).obj
      (ModuleCat.of (R.obj Y) (Shrink.{w} (M.obj Y))))
    { toFun := fun x => (Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
        (M.map f (Shrink.linearEquiv (R.obj X) (M.obj X) x))
      map_add' := by intros; simp
      map_smul' := by
        intro r x
        change (Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
          (M.map f (Shrink.linearEquiv (R.obj X) (M.obj X) (r • x))) =
          (R.map f r) • (Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
            (M.map f (Shrink.linearEquiv (R.obj X) (M.obj X) x))
        rw [(Shrink.linearEquiv (R.obj X) (M.obj X)).map_smul,
          M.map_smul, (Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm.map_smul] }
  map_id X := by
    ext x
    change (Shrink.linearEquiv (R.obj X) (M.obj X)).symm
      (M.map (𝟙 X) (Shrink.linearEquiv (R.obj X) (M.obj X) x)) = x
    simp
  map_comp {X Y Z} f g := by
    ext x
    change (Shrink.linearEquiv (R.obj Z) (M.obj Z)).symm
      (M.map (f ≫ g) (Shrink.linearEquiv (R.obj X) (M.obj X) x)) =
      (Shrink.linearEquiv (R.obj Z) (M.obj Z)).symm
        (M.map g (Shrink.linearEquiv (R.obj Y) (M.obj Y)
          ((Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
            (M.map f (Shrink.linearEquiv (R.obj X) (M.obj X) x)))))
    rw [M.map_comp_apply, LinearEquiv.apply_symm_apply]

/-- The small realization has the original section module at every object. -/
def smallModulePresheafEquiv (M : PresheafOfModules.{v} R)
    [∀ X, Small.{w} (M.obj X)] (X : Cᵒᵖ) :
    (smallModulePresheaf M).obj X ≃ₗ[R.obj X] M.obj X :=
  Shrink.linearEquiv (R.obj X) (M.obj X)

theorem smallModulePresheafEquiv_naturality (M : PresheafOfModules.{v} R)
    [∀ X, Small.{w} (M.obj X)] {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (smallModulePresheaf M).obj X) :
    smallModulePresheafEquiv M Y ((smallModulePresheaf M).map f x) =
      M.map f (smallModulePresheafEquiv M X x) :=
  (Shrink.linearEquiv (R.obj Y) (M.obj Y)).apply_symm_apply _

/-- Shrinking a module sheaf preserves the sheaf condition, by the
natural equivalence on section types. No sheafification is needed. -/
def smallModuleSheaf {O : Sheaf J RingCat.{u}} (M : SheafOfModules.{v} O)
    [∀ X, Small.{w} (M.val.obj X)] : SheafOfModules.{w} O where
  val := smallModulePresheaf M.val
  isSheaf := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{w})
    apply (isSheaf_iff_isSheaf_of_type _ _).2
    apply Presieve.isSheaf_of_nat_equiv
      (fun {X} => (smallModulePresheafEquiv M.val (op X)).symm.toEquiv)
      (fun {X Y} f x => ?_) ((isSheaf_iff_isSheaf_of_type _ _).1
        (Presheaf.isSheaf_comp_of_isSheaf J M.val.presheaf
          (forget AddCommGrpCat.{v}) M.isSheaf))
    apply (smallModulePresheafEquiv M.val (op X)).injective
    exact ((smallModulePresheafEquiv M.val (op X)).apply_symm_apply _).trans
      ((smallModulePresheafEquiv_naturality M.val f.op
        ((smallModulePresheafEquiv M.val (op Y)).symm x)).trans
          (congrArg (fun z => M.val.map f.op z)
            ((smallModulePresheafEquiv M.val (op Y)).apply_symm_apply x))).symm

end Ladic
