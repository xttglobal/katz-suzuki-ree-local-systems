/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleLisseUnit

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u₁ v₁ u₂ v₂ u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
section Free
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [F.IsContinuous J K] {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) [IsIso φ]
  [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

/-- Direct image preserves finite free modules when the coefficient map is invertible. -/
noncomputable def modulePushforwardFiniteFreeIso (r : ℕ) :
    (SheafOfModules.pushforward.{u} φ).obj (finiteFree R r) ≅ finiteFree S r := by
  haveI := moduleUnitToPushforward_isIso φ
  exact PreservesProduct.iso (SheafOfModules.pushforward.{u} φ)
    (fun _ : Fin r => SheafOfModules.unit R) ≪≫
      Pi.mapIso (fun _ => (asIso (SheafOfModules.unitToPushforwardObjUnit φ)).symm)

variable [F.Final]

/-- The counit is invertible on finite free target modules. -/
theorem moduleAdjunctionCounit_finiteFree_isIso (r : ℕ) :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction φ).counit.app (finiteFree R r)) := by
  let A := SheafOfModules.pullbackPushforwardAdjunction φ
  let e := modulePullbackFiniteFreeIso φ r
  haveI := moduleAdjunctionUnit_finiteFree_isIso φ r
  haveI : IsIso (A.counit.app ((SheafOfModules.pullback φ).obj (finiteFree S r))) :=
    IsIso.of_isIso_fac_left (A.left_triangle_components (finiteFree S r))
  exact IsIso.of_isIso_fac_left (A.counit.naturality e.hom)

theorem moduleAdjunctionCounit_isIso_of_iso_finiteFree
    (N : SheafOfModules.{u} R) (r : ℕ) (e : N ≅ finiteFree R r) :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction φ).counit.app N) := by
  haveI := moduleAdjunctionCounit_finiteFree_isIso φ r
  exact IsIso.of_isIso_fac_right
    ((SheafOfModules.pullbackPushforwardAdjunction φ).counit.naturality e.hom).symm
end Free

section Slice
variable {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [PreservesFiniteLimits F] [F.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

/-- Invertibility of the slice counit implies invertibility of the restricted counit. -/
theorem moduleAdjunctionCounit_over_isIso (U : C)
    [(SheafOfModules.pushforward.{u} (coefficientOver φ U)).IsRightAdjoint]
    (N : SheafOfModules.{u} R)
    [IsIso ((SheafOfModules.pullbackPushforwardAdjunction (coefficientOver φ U)).counit.app
      (N.over (F.obj U)))] :
    IsIso (((SheafOfModules.pullbackPushforwardAdjunction φ).counit.app N).over (F.obj U)) := by
  let A := SheafOfModules.pullbackPushforwardAdjunction φ
  let B := SheafOfModules.pullbackPushforwardAdjunction (coefficientOver φ U)
  have hc : A.homEquiv ((SheafOfModules.pushforward φ).obj N) N (A.counit.app N) = 𝟙 _ :=
    (congrArg (A.homEquiv ((SheafOfModules.pushforward φ).obj N) N)
      (A.homEquiv_symm_id N).symm).trans
        (Equiv.apply_symm_apply (A.homEquiv ((SheafOfModules.pushforward φ).obj N) N) (𝟙 _))
  have h := pullbackRestrictionIso_mate φ U ((SheafOfModules.pushforward φ).obj N) N (A.counit.app N)
  rw [hc] at h
  change (A.counit.app N).over (F.obj U) =
    (pullbackRestrictionIso φ U).hom.app ((SheafOfModules.pushforward φ).obj N) ≫
      (B.homEquiv _ _).symm (𝟙 _ ≫ (pushforwardRestrictionIso φ U).hom.app N) at h
  rw [Category.id_comp, Adjunction.homEquiv_counit] at h
  rw [h]
  infer_instance
end Slice

end Ladic
