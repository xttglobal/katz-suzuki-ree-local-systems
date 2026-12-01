/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PullbackLocalLine

@[expose] public section

/-! # The adjoint equation for pulled-back local coefficient lines -/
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

/-- The local equation for a pullback map also implies its adjoint equation. -/
theorem pullback_localLine_adjunct
    (M : SheafOfModules.{u} S) (N : SheafOfModules.{u} R)
    (g : (SheafOfModules.pullback φ).obj M ⟶ N)
    (e : M.over U ≅ SheafOfModules.unit (S.over U))
    (e' : N.over (F.obj U) ≅ SheafOfModules.unit (R.over (F.obj U)))
    (h : g.over (F.obj U) ≫ e'.hom =
      (pullbackRestrictionIso φ U).hom.app M ≫
        (SheafOfModules.pullback (coefficientOver φ U)).map e.hom ≫
          SheafOfModules.pullbackObjUnitToUnit (coefficientOver φ U)) :
    ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ g).over U ≫
      (pushforwardRestrictionIso φ U).hom.app N ≫
        (SheafOfModules.pushforward (coefficientOver φ U)).map e'.hom =
      e.hom ≫ SheafOfModules.unitToPushforwardObjUnit (coefficientOver φ U) := by
  rw [pullbackRestrictionIso_mate φ U M N g, Category.assoc] at h
  have hh := (cancel_epi ((pullbackRestrictionIso φ U).hom.app M)).mp h
  have he := congrArg ((SheafOfModules.pullbackPushforwardAdjunction
    (coefficientOver φ U)).homEquiv _ _) hh
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_left,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit] at he
  simpa only [Category.assoc] using he

noncomputable def pullbackLocalLineIso (M : SheafOfModules.{u} S)
    (e : M.over U ≅ SheafOfModules.unit (S.over U)) :
    ((SheafOfModules.pullback φ).obj M).over (F.obj U) ≅
      SheafOfModules.unit (R.over (F.obj U)) :=
  (pullbackRestrictionIso φ U).app M ≪≫
    (SheafOfModules.pullback (coefficientOver φ U)).mapIso e ≪≫
      asIso (SheafOfModules.pullbackObjUnitToUnit (coefficientOver φ U))

theorem pullbackLocalLineIso_adjunct (M : SheafOfModules.{u} S)
    (e : M.over U ≅ SheafOfModules.unit (S.over U)) :
    ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ (𝟙
      ((SheafOfModules.pullback φ).obj M))).over U ≫
      (pushforwardRestrictionIso φ U).hom.app ((SheafOfModules.pullback φ).obj M) ≫
        (SheafOfModules.pushforward (coefficientOver φ U)).map
          (pullbackLocalLineIso φ U M e).hom =
      e.hom ≫ SheafOfModules.unitToPushforwardObjUnit (coefficientOver φ U) := by
  apply pullback_localLine_adjunct φ U M _ (𝟙 _) e (pullbackLocalLineIso φ U M e)
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _
end Ladic
