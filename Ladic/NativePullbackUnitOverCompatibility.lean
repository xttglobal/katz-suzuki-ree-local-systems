/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLinePullback
import Ladic.NativePullbackUnitHomSection

/-! The pullback unit comparison agrees with its local unit frame on
every inverse-image open. Its adjoint equality is the original
structural ring map on those same sections. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local instance : CategoryTheory.Limits.PreservesFiniteLimits
    (TopologicalSpace.Opens.map f.base) := preservesFiniteLimits_of_flat _

local instance : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := by
  change (Scheme.Modules.pushforward f).IsRightAdjoint
  infer_instance

local instance (U : Y.Opens) :
    (SheafOfModules.pushforward.{u} (coefficientOver f.toRingCatSheafHom U)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u}
      (coefficientOver f.toRingCatSheafHom U).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{u,u,u,u,u} _
  infer_instance

theorem nativePullbackUnit_over (U : Y.Opens) :
    ((nativeModulePullbackUnitIso f).hom).over (f ⁻¹ᵁ U) =
      (nativeModulePullbackLocalLineIso f (SheafOfModules.unit Y.ringCatSheaf)
        U (Iso.refl _)).hom := by
  have ha : ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (nativeModulePullbackUnitIso f).hom) =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map f.base) (S := Y.ringCatSheaf)
      (R := X.ringCatSheaf) f.toRingCatSheafHom
  have hlocal : (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (nativeModulePullbackUnitIso f).hom).over U) ≫
        (pushforwardRestrictionIso f.toRingCatSheafHom U).hom.app
          (SheafOfModules.unit X.ringCatSheaf) ≫
        (SheafOfModules.pushforward (coefficientOver f.toRingCatSheafHom U)).map
          (𝟙 (SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ U)))) =
      𝟙 (SheafOfModules.unit (Y.ringCatSheaf.over U)) ≫
        SheafOfModules.unitToPushforwardObjUnit (coefficientOver f.toRingCatSheafHom U) := by
    rw [ha]
    ext V r
    rfl
  have h := pullback_localLine_eq f.toRingCatSheafHom U
    (SheafOfModules.unit Y.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
    (nativeModulePullbackUnitIso f).hom (Iso.refl _) (Iso.refl _) hlocal
  change ((nativeModulePullbackUnitIso f).hom).over (f ⁻¹ᵁ U) =
    (pullbackRestrictionIso f.toRingCatSheafHom U).hom.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫
      (SheafOfModules.pullback (coefficientOver f.toRingCatSheafHom U)).map
        (𝟙 ((SheafOfModules.unit Y.ringCatSheaf).over U)) ≫
        SheafOfModules.pullbackObjUnitToUnit (coefficientOver f.toRingCatSheafHom U)
  simpa only [Iso.refl_hom, Category.comp_id] using h

end Ladic
