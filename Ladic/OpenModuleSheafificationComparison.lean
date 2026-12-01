/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-! Module sheafification commutes with restriction along an open
immersion. The comparison retains the canonical presheaf unit. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

def openImmersionInverseRingMap : X.presheaf ⟶ f.opensFunctor.op ⋙ Y.presheaf :=
  { app U := (f.appIso U.unop).inv }

def openModulePresheafRestriction : Y.PresheafOfModules ⥤ X.PresheafOfModules :=
  PresheafOfModules.pushforward
    (whiskerRight (openImmersionInverseRingMap f) (forget₂ CommRingCat RingCat))

def openModuleSheafificationRestrictionMap (P : Y.PresheafOfModules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      ((openModulePresheafRestriction f).obj P) ⟶
    (Scheme.Modules.restrictFunctor f).obj
      ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
    ((openModulePresheafRestriction f).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P))

theorem openModuleSheafificationRestrictionMap_forget (P : Y.PresheafOfModules) :
    (SheafOfModules.toSheaf X.ringCatSheaf).map
      (openModuleSheafificationRestrictionMap f P) =
    (f.opensFunctor.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u}
      (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y)).hom.app P.presheaf := by
  apply (sheafToPresheaf _ _).map_injective
  change ((SheafOfModules.toSheaf X.ringCatSheaf).map
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm _)).hom = _
  rw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  change _ = ((f.opensFunctor.pushforwardContinuousSheafificationCompatibility
    AddCommGrpCat.{u} (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y)).hom.app P.presheaf).hom
  rw [Functor.pushforwardContinuousSheafificationCompatibility_hom_app_hom]
  rfl

instance openModuleSheafificationRestrictionMap_isIso (P : Y.PresheafOfModules) :
    IsIso (openModuleSheafificationRestrictionMap f P) := by
  haveI : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map
      (openModuleSheafificationRestrictionMap f P)) := by
    rw [openModuleSheafificationRestrictionMap_forget]
    infer_instance
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf X.ringCatSheaf)

def openModuleSheafificationRestrictionIso (P : Y.PresheafOfModules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      ((openModulePresheafRestriction f).obj P) ≅
    (Scheme.Modules.restrictFunctor f).obj
      ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P) :=
  asIso (openModuleSheafificationRestrictionMap f P)

end Ladic
