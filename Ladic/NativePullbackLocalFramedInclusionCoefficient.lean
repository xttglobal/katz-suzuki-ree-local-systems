/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativePullbackUnitOverCompatibility
import Ladic.NativePullbackFramedInclusionCoefficient
import Ladic.NativeOverUnitEndomorphismCoordinate

/-! Framed inclusion coefficients on an open are carried by the same
structural ring map under pullback. The slice adjunction is normalized. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

local instance : CategoryTheory.Limits.PreservesFiniteLimits
    (TopologicalSpace.Opens.map f.base) := preservesFiniteLimits_of_flat _

local instance : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := by
  change (Scheme.Modules.pushforward f).IsRightAdjoint
  infer_instance

local instance :
    (SheafOfModules.pushforward.{u} (coefficientOver f.toRingCatSheafHom U)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u}
      (coefficientOver f.toRingCatSheafHom U).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{u,u,u,u,u} _
  infer_instance

def nativeSlicePullbackUnitIso :
    (SheafOfModules.pullback (coefficientOver f.toRingCatSheafHom U)).obj
        (SheafOfModules.unit (Y.ringCatSheaf.over U)) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ U)) :=
  asIso (SheafOfModules.pullbackObjUnitToUnit (coefficientOver f.toRingCatSheafHom U))

theorem nativeSlicePullbackUnit_coefficient
    (d : (SheafOfModules.pullback (coefficientOver f.toRingCatSheafHom U)).obj
      (SheafOfModules.unit (Y.ringCatSheaf.over U)) ⟶
        SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ U))) :
    nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ U)
        ((nativeSlicePullbackUnitIso f U).inv ≫ d) =
      ((SheafOfModules.pullbackPushforwardAdjunction
        (coefficientOver f.toRingCatSheafHom U)).homEquiv _ _ d).val.app
          (op (Over.mk (𝟙 U))) (1 : Γ(Y, U)) := by
  let a := SheafOfModules.pullbackPushforwardAdjunction
    (coefficientOver f.toRingCatSheafHom U)
  let t := (nativeSlicePullbackUnitIso f U).inv ≫ d
  have hd : d = (nativeSlicePullbackUnitIso f U).hom ≫ t := by
    exact (Iso.hom_inv_id_assoc (nativeSlicePullbackUnitIso f U) d).symm
  have hu : a.homEquiv _ _ (nativeSlicePullbackUnitIso f U).hom =
      SheafOfModules.unitToPushforwardObjUnit (coefficientOver f.toRingCatSheafHom U) :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (coefficientOver f.toRingCatSheafHom U)
  have he : a.homEquiv _ _ d =
      SheafOfModules.unitToPushforwardObjUnit (coefficientOver f.toRingCatSheafHom U) ≫
        (SheafOfModules.pushforward (coefficientOver f.toRingCatSheafHom U)).map t :=
    (congrArg (a.homEquiv _ _) hd).trans
      ((a.homEquiv_naturality_right (nativeSlicePullbackUnitIso f U).hom t).trans
        (congrArg (fun z => z ≫
          (SheafOfModules.pushforward (coefficientOver f.toRingCatSheafHom U)).map t) hu))
  have hv := congrArg (fun z => z.val.app (op (Over.mk (𝟙 U)))
    (1 : Γ(Y, U))) he
  change (a.homEquiv _ _ d).val.app (op (Over.mk (𝟙 U))) (1 : Γ(Y, U)) =
    t.val.app (op (Over.mk (𝟙 (f ⁻¹ᵁ U)))) ((f.app U) (1 : Γ(Y, U))) at hv
  have h1 : (f.app U) (1 : Γ(Y, U)) = (1 : Γ(X, f ⁻¹ᵁ U)) := (f.app U).hom.map_one
  exact (hv.trans (congrArg
    (fun r : Γ(X, f ⁻¹ᵁ U) => t.val.app (op (Over.mk (𝟙 (f ⁻¹ᵁ U)))) r) h1)).symm

theorem nativeSlicePullbackFramed_coefficient {M : Y.Modules}
    (e : M.over U ≅ SheafOfModules.unit (Y.ringCatSheaf.over U))
    (d : (SheafOfModules.pullback (coefficientOver f.toRingCatSheafHom U)).obj
        (M.over U) ⟶ SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ U))) :
    nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ U)
      (((SheafOfModules.pullback (coefficientOver f.toRingCatSheafHom U)).mapIso e ≪≫
        nativeSlicePullbackUnitIso f U).inv ≫ d) =
      ((SheafOfModules.pullbackPushforwardAdjunction
        (coefficientOver f.toRingCatSheafHom U)).homEquiv _ _ d).val.app
          (op (Over.mk (𝟙 U)))
            (e.inv.val.app (op (Over.mk (𝟙 U))) (1 : Γ(Y, U))) := by
  let a := SheafOfModules.pullbackPushforwardAdjunction
    (coefficientOver f.toRingCatSheafHom U)
  let d' := (SheafOfModules.pullback (coefficientOver f.toRingCatSheafHom U)).map e.inv ≫ d
  have hc : ((SheafOfModules.pullback (coefficientOver f.toRingCatSheafHom U)).mapIso e ≪≫
      nativeSlicePullbackUnitIso f U).inv ≫ d =
      (nativeSlicePullbackUnitIso f U).inv ≫ d' := by
    exact Category.assoc _ _ _
  have hn := nativeSlicePullbackUnit_coefficient f U d'
  have ha : a.homEquiv _ _ d' = e.inv ≫ a.homEquiv _ _ d :=
    a.homEquiv_naturality_left e.inv d
  have hv := congrArg (fun z => z.val.app (op (Over.mk (𝟙 U)))
    (1 : Γ(Y, U))) ha
  exact (congrArg (nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ U)) hc).trans
    (hn.trans hv)

theorem nativePullbackLocalFramedInclusionCoefficient {M : Y.Modules}
    (e : M.over U ≅ SheafOfModules.unit (Y.ringCatSheaf.over U))
    (ι : M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ U)
      ((nativeModulePullbackLocalLineIso f M U e).inv ≫
        ((Scheme.Modules.pullback f).map ι ≫ (nativeModulePullbackUnitIso f).hom).over
          (f ⁻¹ᵁ U)) =
      (f.app U) (nativeOverUnitEndomorphismCoefficient U (e.inv ≫ ι.over U)) := by
  let g := (Scheme.Modules.pullback f).map ι ≫ (nativeModulePullbackUnitIso f).hom
  let p := (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ g).over U) ≫
    (pushforwardRestrictionIso f.toRingCatSheafHom U).hom.app
      (SheafOfModules.unit X.ringCatSheaf)
  let a := SheafOfModules.pullbackPushforwardAdjunction
    (coefficientOver f.toRingCatSheafHom U)
  let d := (a.homEquiv _ _).symm p
  let r := (pullbackRestrictionIso f.toRingCatSheafHom U).app M
  let l := (SheafOfModules.pullback
    (coefficientOver f.toRingCatSheafHom U)).mapIso e ≪≫ nativeSlicePullbackUnitIso f U
  have hm : g.over (f ⁻¹ᵁ U) =
      (pullbackRestrictionIso f.toRingCatSheafHom U).hom.app M ≫ d :=
    pullbackRestrictionIso_mate f.toRingCatSheafHom U M _ g
  have ht : (nativeModulePullbackLocalLineIso f M U e).inv ≫ g.over (f ⁻¹ᵁ U) =
      ((SheafOfModules.pullback (coefficientOver f.toRingCatSheafHom U)).mapIso e ≪≫
        nativeSlicePullbackUnitIso f U).inv ≫ d := by
    change (r ≪≫ l).inv ≫ g.over (f ⁻¹ᵁ U) = l.inv ≫ d
    have hmr : g.over (f ⁻¹ᵁ U) = r.hom ≫ d := hm
    exact (congrArg (fun z => (r ≪≫ l).inv ≫ z) hmr).trans
      (by simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc])
  have hp : a.homEquiv _ _ d = p := (a.homEquiv _ _).apply_symm_apply p
  have hs := (nativeSlicePullbackFramed_coefficient f U e d).trans
    (congrArg (fun z => z.val.app (op (Over.mk (𝟙 U)))
      (e.inv.val.app (op (Over.mk (𝟙 U))) (1 : Γ(Y, U)))) hp)
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (nativeModulePullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  have ha : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ g =
      ι ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left
      ι (nativeModulePullbackUnitIso f).hom).trans
        (congrArg (fun z => ι ≫ z) hu)
  have he := congrArg (fun z => (z.over U ≫
    (pushforwardRestrictionIso f.toRingCatSheafHom U).hom.app
      (SheafOfModules.unit X.ringCatSheaf)).val.app (op (Over.mk (𝟙 U)))
        (e.inv.val.app (op (Over.mk (𝟙 U))) (1 : Γ(Y, U)))) ha
  exact (congrArg (nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ U)) ht).trans
    (hs.trans he)

end Ladic
