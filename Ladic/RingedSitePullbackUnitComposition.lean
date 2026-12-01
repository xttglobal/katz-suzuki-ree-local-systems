/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! Canonical coefficient-line maps commute with the composition
comparison. The forward ring-map equality is proved on sections, and
adjunction uniqueness transports that equality to inverse image. No
choice of a coefficient action replaces the map. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u v₁ v₂ v₃ u₁ u₂ u₃
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem adjunctionUniq_homEquiv_comp
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L L' : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R)
    (X : C) (Y : D) (f : L'.obj X ⟶ Y) :
    a.homEquiv X Y ((Adjunction.leftAdjointUniq a b).hom.app X ≫ f) =
      b.homEquiv X Y f := by
  rw [Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  exact (b.homEquiv_unit (f := f)).symm

variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {K' : GrothendieckTopology E} {F : C ⥤ D} {G : D ⥤ E}
  [F.IsContinuous J K] [G.IsContinuous K K'] [(F ⋙ G).IsContinuous J K']
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  {T : Sheaf K' RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat.{u} K K').obj T)

theorem ringedSiteUnitToPushforward_comp :
    SheafOfModules.unitToPushforwardObjUnit φ ≫
        (SheafOfModules.pushforward φ).map
          (SheafOfModules.unitToPushforwardObjUnit ψ) ≫
        (SheafOfModules.pushforwardComp φ ψ).hom.app (SheafOfModules.unit T) =
      SheafOfModules.unitToPushforwardObjUnit (F := F ⋙ G)
        (φ ≫ (F.sheafPushforwardContinuous RingCat.{u} J K).map ψ) := by
  ext X x
  rfl

variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
  [(SheafOfModules.pushforward.{u} ψ).IsRightAdjoint]

theorem ringedSitePullbackUnit_comp :
    (Adjunction.leftAdjointUniq
        (((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).comp
          (SheafOfModules.pullbackPushforwardAdjunction.{u} ψ)).ofNatIsoRight
            (SheafOfModules.pushforwardComp φ ψ))
        (SheafOfModules.pullbackPushforwardAdjunction.{u} (F := F ⋙ G)
          (φ ≫ (F.sheafPushforwardContinuous RingCat.{u} J K).map ψ))).hom.app
          (SheafOfModules.unit S) ≫
        SheafOfModules.pullbackObjUnitToUnit (F := F ⋙ G)
          (φ ≫ (F.sheafPushforwardContinuous RingCat.{u} J K).map ψ) =
      (SheafOfModules.pullback ψ).map
          (SheafOfModules.pullbackObjUnitToUnit φ) ≫
        SheafOfModules.pullbackObjUnitToUnit ψ := by
  let a := ((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).comp
    (SheafOfModules.pullbackPushforwardAdjunction.{u} ψ)).ofNatIsoRight
      (SheafOfModules.pushforwardComp φ ψ)
  apply (a.homEquiv _ _).injective
  rw [adjunctionUniq_homEquiv_comp,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  change _ = a.homEquiv _ _ _
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  change _ =
    (SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _
      ((SheafOfModules.pullbackPushforwardAdjunction ψ).homEquiv _ _ _) ≫ _
  rw [Adjunction.homEquiv_naturality_left,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit,
    Adjunction.homEquiv_naturality_right,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  exact (ringedSiteUnitToPushforward_comp φ ψ).symm

end Ladic
