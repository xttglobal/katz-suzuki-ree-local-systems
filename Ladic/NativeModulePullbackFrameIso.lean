/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGeometricLinePullback
public import Ladic.PullbackLocalLine
public import Ladic.ModuleUnitHom

/-! An adjoint map carrying a local frame to a local frame has
invertible transpose on the inverse-image open. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
  nativeOpensPullback_preservesFiniteLimits nativeModulePullback_pushforwardRightAdjoint
  nativeModulePullback_sliceRightAdjoint

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (N : X.Modules)
  (U : Y.Opens) (a : M ⟶ (Scheme.Modules.pushforward f).obj N)
  (e : M.over U ≅ SheafOfModules.unit (Y.ringCatSheaf.over U))
  (e' : N.over (f ⁻¹ᵁ U) ≅ SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ U)))
  (h : a.val.app (op U) (e.inv.val.app (op (Over.mk (𝟙 U)))
      (1 : Y.ringCatSheaf.obj.obj (op U))) =
    e'.inv.val.app (op (Over.mk (𝟙 (f ⁻¹ᵁ U))))
      (1 : X.ringCatSheaf.obj.obj (op (f ⁻¹ᵁ U))))

include h

/-- Checking the image of the single frame section suffices for the
coefficient-line equation on the whole slice. -/
theorem nativeModulePullback_frame_equation :
    a.over U ≫ (pushforwardRestrictionIso f.toRingCatSheafHom U).hom.app N ≫
      (SheafOfModules.pushforward (coefficientOver f.toRingCatSheafHom U)).map e'.hom =
    e.hom ≫ SheafOfModules.unitToPushforwardObjUnit
      (coefficientOver f.toRingCatSheafHom U) := by
  have he : e.inv ≫ a.over U =
      SheafOfModules.unitToPushforwardObjUnit (coefficientOver f.toRingCatSheafHom U) ≫
        (SheafOfModules.pushforward (coefficientOver f.toRingCatSheafHom U)).map e'.inv ≫
        (pushforwardRestrictionIso f.toRingCatSheafHom U).inv.app N := by
    apply (((((Scheme.Modules.pushforward f).obj N).over U).unitHomEquiv).trans
      (moduleOverSectionsEquiv ((Scheme.Modules.pushforward f).obj N) U)).injective
    change a.val.app (op U) (e.inv.val.app (op (Over.mk (𝟙 U)))
        (1 : Y.ringCatSheaf.obj.obj (op U))) =
      e'.inv.val.app (op (Over.mk (𝟙 (f ⁻¹ᵁ U))))
        ((f.toRingCatSheafHom.hom.app (op U)) 1)
    simpa only [map_one] using h
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc, he]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  exact (congrArg (fun b =>
    SheafOfModules.unitToPushforwardObjUnit (coefficientOver f.toRingCatSheafHom U) ≫ b)
    ((SheafOfModules.pushforward (coefficientOver f.toRingCatSheafHom U)).map_id
      (SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ U))))).trans (Category.comp_id _)

/-- The transpose is an isomorphism on the inverse-image of the framed open. -/
theorem nativeModulePullback_frame_isIso :
    IsIso ((((SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom).homEquiv
      M N).symm a).over (f ⁻¹ᵁ U)) := by
  apply pullback_localLine_isIso f.toRingCatSheafHom U M N _ e e'
  rw [Equiv.apply_symm_apply]
  exact nativeModulePullback_frame_equation f M N U a e e' h

end Ladic
