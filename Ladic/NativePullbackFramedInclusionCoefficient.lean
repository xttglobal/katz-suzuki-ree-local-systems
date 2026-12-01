/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativePullbackFramedUnitHomSection

/-! The original coefficient of a framed map to the structural unit is
transported by the scheme ring map under module pullback. No exactness
or flatness of inverse image is used. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativePullbackFramedInclusionCoefficient {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} (e : M ≅ SheafOfModules.unit Y.ringCatSheaf)
    (ι : M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    nativeUnitHomGlobalSection (SheafOfModules.unit X.ringCatSheaf)
      (((Scheme.Modules.pullback f).mapIso e ≪≫ nativeModulePullbackUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map ι ≫ (nativeModulePullbackUnitIso f).hom) =
      f.appTop (show Γ(Y, ⊤) from
        ι.val.app (op ⊤) (e.inv.val.app (op ⊤) (1 : Γ(Y, ⊤)))) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let u := (nativeModulePullbackUnitIso f).hom
  have hu : a.homEquiv _ _ u =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map f.base) (S := Y.ringCatSheaf)
      (R := X.ringCatSheaf) f.toRingCatSheafHom
  have ha : a.homEquiv _ _ ((Scheme.Modules.pullback f).map ι ≫ u) =
      ι ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    (a.homEquiv_naturality_left ι u).trans
      (congrArg (fun z => ι ≫ z) hu)
  have hv := congrArg (fun z => z.val.app (op ⊤)
    (e.inv.val.app (op ⊤) (1 : Γ(Y, ⊤)))) ha
  exact (nativePullbackFramedUnitHom_section f e
    ((Scheme.Modules.pullback f).map ι ≫ u)).trans hv

end Ladic
