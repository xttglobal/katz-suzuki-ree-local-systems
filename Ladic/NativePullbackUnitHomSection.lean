/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeUnitHomGlobalSection
public import Ladic.NativeGeometricLinePullback

/-! The pullback of a structural unit is normalized by its adjunction.
The image of its unit generator is the pushforward adjoint's value at
one. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeUnitHom_ext_top {X : Scheme.{u}} (M : X.Modules)
    (φ ψ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (h : nativeUnitHomGlobalSection M φ = nativeUnitHomGlobalSection M ψ) : φ = ψ :=
  (nativeUnitHom_eq_globalSectionUnitMap M φ).trans
    ((congrArg (nativeGlobalSectionUnitMap M) h).trans
      (nativeUnitHom_eq_globalSectionUnitMap M ψ).symm)

theorem nativePullbackUnitHom_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules)
    (d : (Scheme.Modules.pullback f).obj
      (SheafOfModules.unit Y.ringCatSheaf) ⟶ M) :
    nativeUnitHomGlobalSection M ((nativeModulePullbackUnitIso f).inv ≫ d) =
      (show Γ(M, ⊤) from
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
          (SheafOfModules.unit Y.ringCatSheaf) M d).val.app (op ⊤)
            (1 : Γ(Y, ⊤)))) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let t := (nativeModulePullbackUnitIso f).inv ≫ d
  have hd : d = (nativeModulePullbackUnitIso f).hom ≫ t := by
    dsimp only [t]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hu : a.homEquiv _ _ (nativeModulePullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map f.base) (S := Y.ringCatSheaf)
      (R := X.ringCatSheaf) f.toRingCatSheafHom
  have he : a.homEquiv _ _ d =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward f).map t :=
    (congrArg (a.homEquiv _ _) hd).trans
      ((a.homEquiv_naturality_right (nativeModulePullbackUnitIso f).hom t).trans
        (congrArg (fun z => z ≫ (Scheme.Modules.pushforward f).map t) hu))
  have hv := congrArg (fun z => z.val.app (op ⊤) (1 : Γ(Y, ⊤))) he
  change (show Γ(M, ⊤) from (a.homEquiv _ _ d).val.app (op ⊤) (1 : Γ(Y, ⊤))) =
    t.val.app (op ⊤) (f.appTop (1 : Γ(Y, ⊤))) at hv
  rw [f.appTop.hom.map_one] at hv
  exact hv.symm

end Ladic
