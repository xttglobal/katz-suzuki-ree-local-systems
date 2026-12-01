/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativePullbackUnitHomSection

/-! The section of a pulled-back unit frame is evaluated through the
pullback adjunction. All module objects stay abstract here. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativePullbackFramedUnitHom_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} {N : X.Modules}
    (e : M ≅ SheafOfModules.unit Y.ringCatSheaf)
    (d : (Scheme.Modules.pullback f).obj M ⟶ N) :
    nativeUnitHomGlobalSection N
      (((Scheme.Modules.pullback f).mapIso e ≪≫ nativeModulePullbackUnitIso f).inv ≫ d) =
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ d).val.app (op ⊤))
        (e.inv.val.app (op ⊤) (1 : Γ(Y, ⊤))) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let d' := (Scheme.Modules.pullback f).map e.inv ≫ d
  have hc : ((Scheme.Modules.pullback f).mapIso e ≪≫ nativeModulePullbackUnitIso f).inv ≫ d =
      (nativeModulePullbackUnitIso f).inv ≫ d' := by
    dsimp only [Iso.trans_inv, Functor.mapIso_inv, d']
    rw [Category.assoc]
  have hn := nativePullbackUnitHom_section f N d'
  have ha : a.homEquiv _ _ d' = e.inv ≫ a.homEquiv _ _ d :=
    a.homEquiv_naturality_left e.inv d
  have hv := congrArg (fun z => z.val.app (op ⊤) (1 : Γ(Y, ⊤))) ha
  exact (congrArg (nativeUnitHomGlobalSection N) hc).trans (hn.trans hv)

theorem nativePullbackFramedUnitHom_adjoint_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} {N : X.Modules}
    (e : M ≅ SheafOfModules.unit Y.ringCatSheaf)
    (p : M ⟶ (Scheme.Modules.pushforward f).obj N) :
    nativeUnitHomGlobalSection N
      (((Scheme.Modules.pullback f).mapIso e ≪≫ nativeModulePullbackUnitIso f).inv ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm p) =
      p.val.app (op ⊤) (e.inv.val.app (op ⊤) (1 : Γ(Y, ⊤))) := by
  have hs := nativePullbackFramedUnitHom_section f e
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm p)
  exact hs.trans (congrArg (fun z => z.val.app (op ⊤)
    (e.inv.val.app (op ⊤) (1 : Γ(Y, ⊤))))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply p))

end Ladic
