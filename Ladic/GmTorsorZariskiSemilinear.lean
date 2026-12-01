/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleZariskiModuleBaseChange
public import Ladic.SmallModulePushforwardMap
public import Ladic.GmTorsorZariskiFrames
public import Ladic.ProetaleTorsorAssociatedLineSemilinear

/-! An equivariant torsor map induces a morphism between the associated
modules and preserves their canonical frames. The construction uses
regular-function pullback and the checked section shrinking. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup Y))
  (Q : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))

def gmTorsorZariskiBaseChangeMap
    (b : proetaleTorsorAssociatedLine Y P ⟶
      (SheafOfModules.pushforward (proetaleModuleRingMap f)).obj
        (proetaleTorsorAssociatedLine X Q)) :
    gmTorsorZariskiModule Y P ⟶ (Scheme.Modules.pushforward f).obj
      (gmTorsorZariskiModule X Q) :=
  smallModulePushforwardMap f.toRingCatSheafHom
    (gmTorsorZariskiLargeModule Y P) (gmTorsorZariskiLargeModule X Q)
    (proetaleZariskiNativeModuleBaseChangeMap f
      (proetaleTorsorAssociatedLine Y P) (proetaleTorsorAssociatedLine X Q) b)

theorem gmTorsorZariskiBaseChangeMap_coordinate
    (b : proetaleTorsorAssociatedLine Y P ⟶
      (SheafOfModules.pushforward (proetaleModuleRingMap f)).obj
        (proetaleTorsorAssociatedLine X Q))
    (U : Y.Opens) (x : (gmTorsorZariskiModule Y P).val.obj (op U)) :
    gmTorsorZariskiSectionEquiv X Q (f ⁻¹ᵁ U)
        ((gmTorsorZariskiBaseChangeMap f P Q b).val.app (op U) x) =
      (proetaleTorsorAssociatedLine X Q).val.map
        (proetaleOpenBaseChangeObjIso f U).hom.op
        (b.val.app (op (ProEt.mk U.ι)) (gmTorsorZariskiSectionEquiv Y P U x)) :=
  smallModulePushforwardMap_coordinate f.toRingCatSheafHom
    (gmTorsorZariskiLargeModule Y P) (gmTorsorZariskiLargeModule X Q)
    (proetaleZariskiNativeModuleBaseChangeMap f
      (proetaleTorsorAssociatedLine Y P) (proetaleTorsorAssociatedLine X Q) b) (op U) x

variable
  (h : P.carrier ⟶
    ((proetaleBaseChange f).sheafPushforwardContinuous (Type (u+1))
      (ProEt.topology Y) (ProEt.topology X)).obj Q.carrier)
  (hh : ∀ (U : Y.ProEtᵒᵖ) (a : (largeProetaleMultiplicativeGroup Y).obj.obj U)
    (p : P.carrier.obj.obj U), h.hom.app U (P.act a p) =
      Q.act ((proetaleGmBaseChange f).hom.app U a) (h.hom.app U p))

/-- Semilinear pushforward of associated modules. -/
def gmTorsorZariskiSemilinearMap :
    gmTorsorZariskiModule Y P ⟶ (Scheme.Modules.pushforward f).obj
      (gmTorsorZariskiModule X Q) :=
  gmTorsorZariskiBaseChangeMap f P Q
    (proetaleTorsorAssociatedLineSemilinearMap f P Q h hh)

/-- The target point is the restriction of the image torsor point from
the categorical fiber product to the inverse-image open. -/
def gmTorsorOpenPullbackPoint (U : Y.Opens)
    (p : P.carrier.obj.obj (op (ProEt.mk U.ι))) :
    Q.carrier.obj.obj (op (ProEt.mk (f ⁻¹ᵁ U).ι)) :=
  Q.carrier.obj.map (proetaleOpenBaseChangeObjIso f U).hom.op
    (h.hom.app (op (ProEt.mk U.ι)) p)

/-- The map preserves the local torsor frames. -/
theorem gmTorsorZariskiSemilinearMap_frame (U : Y.Opens)
    (p : P.carrier.obj.obj (op (ProEt.mk U.ι))) :
    (gmTorsorZariskiSemilinearMap f P Q h hh).val.app (op U)
        (gmTorsorZariskiFrame Y P U p).val =
      (gmTorsorZariskiFrame X Q (f ⁻¹ᵁ U)
        (gmTorsorOpenPullbackPoint f P Q h U p)).val := by
  let b := proetaleTorsorAssociatedLineSemilinearMap f P Q h hh
  let eP := gmTorsorZariskiSectionEquiv Y P U
  let eQ := gmTorsorZariskiSectionEquiv X Q (f ⁻¹ᵁ U)
  let zp := torsorAssociatedLineFrame.{u+1,u} (largeProetaleStructureRing Y)
    (proetaleStructureUnitsTorsor Y P) p
  have hp : eP (gmTorsorZariskiFrame Y P U p).val = zp.val :=
    eP.apply_symm_apply _
  have hb := proetaleTorsorAssociatedLineSemilinearMap_frame f P Q h hh
    (op (ProEt.mk U.ι)) p
  have hr := congrArg Subtype.val
    (torsorAssociatedLineFrame_restrict.{u+1,u} (largeProetaleStructureRing X)
      (proetaleStructureUnitsTorsor X Q) (proetaleOpenBaseChangeObjIso f U).hom
      (h.hom.app (op (ProEt.mk U.ι)) p))
  apply eQ.injective
  exact (gmTorsorZariskiBaseChangeMap_coordinate f P Q b U
    (gmTorsorZariskiFrame Y P U p).val).trans
    ((congrArg (fun z : (proetaleTorsorAssociatedLine Y P).val.obj
        (op (ProEt.mk U.ι)) =>
      (proetaleTorsorAssociatedLine X Q).val.map
        (proetaleOpenBaseChangeObjIso f U).hom.op (b.val.app (op (ProEt.mk U.ι)) z)) hp).trans
      ((congrArg (fun z : (proetaleTorsorAssociatedLine X Q).val.obj
          ((proetaleBaseChange f).op.obj (op (ProEt.mk U.ι))) =>
        (proetaleTorsorAssociatedLine X Q).val.map
          (proetaleOpenBaseChangeObjIso f U).hom.op z) hb).trans
        (hr.trans (eQ.apply_symm_apply _).symm)))

end Ladic
