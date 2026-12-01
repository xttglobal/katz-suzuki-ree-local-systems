/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SliceRestrictionDirectImage

@[expose] public section
open CategoryTheory Limits
universe u₁ v₁ u₂ v₂ u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [PreservesFiniteLimits F] [F.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) (U : C)
  [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
  [(SheafOfModules.pushforward.{u} (coefficientOver φ U)).IsRightAdjoint]
  (M : SheafOfModules.{u} S) (N : SheafOfModules.{u} R)
  (g : (SheafOfModules.pullback φ).obj M ⟶ N)
  (e : M.over U ≅ SheafOfModules.unit (S.over U))
  (e' : N.over (F.obj U) ≅ SheafOfModules.unit (R.over (F.obj U)))
  (h : ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ g).over U ≫
    (pushforwardRestrictionIso φ U).hom.app N ≫
      (SheafOfModules.pushforward (coefficientOver φ U)).map e'.hom =
    e.hom ≫ SheafOfModules.unitToPushforwardObjUnit (coefficientOver φ U))

include h
/-- A coefficient-line equation for the adjoint identifies the restricted pullback map. -/
theorem pullback_localLine_eq :
    g.over (F.obj U) ≫ e'.hom =
    (pullbackRestrictionIso φ U).hom.app M ≫
      (SheafOfModules.pullback (coefficientOver φ U)).map e.hom ≫
        SheafOfModules.pullbackObjUnitToUnit (coefficientOver φ U) := by
  rw [pullbackRestrictionIso_mate φ U M N g, Category.assoc]
  congr 1
  apply ((SheafOfModules.pullbackPushforwardAdjunction (coefficientOver φ U)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_left,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  simpa only [Category.assoc] using h

/-- Such a pullback comparison is an isomorphism on the trivializing slice. -/
theorem pullback_localLine_isIso : IsIso (g.over (F.obj U)) := by
  haveI : (Over.post (X := U) F).Final := inferInstance
  have heq := pullback_localLine_eq φ U M N g e e' h
  haveI : IsIso (g.over (F.obj U) ≫ e'.hom) := by rw [heq]; infer_instance
  exact IsIso.of_isIso_comp_right (g.over (F.obj U)) e'.hom
end Ladic
