/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.CoverLifting

@[expose] public section

/-! # Module sheafification and restriction to a site object
The canonical comparison is obtained from the sheafification adjunction;
its underlying additive map is mathlib's restriction/sheafification comparison.
-/
open CategoryTheory
universe u v w r
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{r}) (U : C)
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]

noncomputable def moduleSheafificationRestrictionMap
    (M : PresheafOfModules.{w} R.obj) :
    (PresheafOfModules.sheafification (𝟙 (R.over U).obj)).obj
      ((PresheafOfModules.pushforward₀ (Over.forget U) R.obj).obj M) ⟶
    ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M).over U :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (R.over U).obj)).symm
    ((PresheafOfModules.pushforward₀ (Over.forget U) R.obj).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app M))

variable [∀ (F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{w}),
  (Over.forget U).op.HasPointwiseRightKanExtension F]

theorem moduleSheafificationRestrictionMap_forget
    (M : PresheafOfModules.{w} R.obj) :
    (SheafOfModules.toSheaf (R.over U)).map (moduleSheafificationRestrictionMap R U M) =
    ((Over.forget U).pushforwardContinuousSheafificationCompatibility
      AddCommGrpCat.{w} (J.over U) J).hom.app M.presheaf := by
  apply (sheafToPresheaf _ _).map_injective
  change ((SheafOfModules.toSheaf (R.over U)).map
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 (R.over U).obj)).symm _)).hom = _
  rw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  change _ = (((Over.forget U).pushforwardContinuousSheafificationCompatibility
    AddCommGrpCat.{w} (J.over U) J).hom.app M.presheaf).hom
  rw [Functor.pushforwardContinuousSheafificationCompatibility_hom_app_hom]
  rfl

instance moduleSheafificationRestrictionMap_isIso
    (M : PresheafOfModules.{w} R.obj) :
    IsIso (moduleSheafificationRestrictionMap R U M) := by
  haveI : IsIso ((SheafOfModules.toSheaf (R.over U)).map
      (moduleSheafificationRestrictionMap R U M)) := by
    rw [moduleSheafificationRestrictionMap_forget]
    infer_instance
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf (R.over U))

noncomputable def moduleSheafificationRestrictionIso
    (M : PresheafOfModules.{w} R.obj) :
    (PresheafOfModules.sheafification (𝟙 (R.over U).obj)).obj
      ((PresheafOfModules.pushforward₀ (Over.forget U) R.obj).obj M) ≅
    ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M).over U :=
  asIso (moduleSheafificationRestrictionMap R U M)
end Ladic
