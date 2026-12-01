/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleModuleBaseChange
public import Ladic.ProetaleTorsorAssociatedLine
public import Ladic.TorsorAssociatedLineUniversalMap

/-! An equivariant torsor map under geometric base change induces the
semilinear associated-module map. Local frame values determine it by the
source torsor's proved local nonemptiness. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup Y))
  (Q : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
  (h : P.carrier ⟶
    ((proetaleBaseChange f).sheafPushforwardContinuous (Type (u+1))
      (ProEt.topology Y) (ProEt.topology X)).obj Q.carrier)
  (hh : ∀ (U : Y.ProEtᵒᵖ) (a : (largeProetaleMultiplicativeGroup Y).obj.obj U)
    (p : P.carrier.obj.obj U), h.hom.app U (P.act a p) =
      Q.act ((proetaleGmBaseChange f).hom.app U a) (h.hom.app U p))

def proetaleTorsorAssociatedLineFrameFamily :
    TorsorModuleFamily.{u+1,u} (largeProetaleStructureRing Y) (proetaleStructureUnitsTorsor Y P)
      ((SheafOfModules.pushforward (proetaleModuleRingMap f)).obj (proetaleTorsorAssociatedLine X Q)) where
  app {U} p :=
    (torsorAssociatedLineFrame.{u+1,u} (largeProetaleStructureRing X)
      (proetaleStructureUnitsTorsor X Q) (h.hom.app U p)).val
  naturality {U V} k p := by
    have he := congrArg Subtype.val
      (torsorAssociatedLineFrame_restrict.{u+1,u} (largeProetaleStructureRing X)
        (proetaleStructureUnitsTorsor X Q) ((proetaleBaseChange f).map k.unop)
        (h.hom.app U p))
    have hn : Q.carrier.obj.map ((proetaleBaseChange f).op.map k) (h.hom.app U p) =
        h.hom.app V (P.carrier.obj.map k p) :=
      (congrArg (fun z => z p) (h.hom.naturality k)).symm
    exact he.trans (congrArg (fun q =>
      (torsorAssociatedLineFrame.{u+1,u} (largeProetaleStructureRing X)
        (proetaleStructureUnitsTorsor X Q) q).val) hn)
  equivariant {U} a p := by
    let a' := Units.map ((largeProetaleStructureBaseChange f).hom.app U).hom.toMonoidHom a
    have he : h.hom.app U
        ((proetaleStructureUnitsTorsor Y P).act (Additive.ofMul a) p) =
        (proetaleStructureUnitsTorsor X Q).act (Additive.ofMul a') (h.hom.app U p) :=
      (hh U ((largeProetaleStructureUnitsIso Y).hom.hom.app U (Additive.ofMul a)) p).trans
        (congrArg (fun b => Q.act b (h.hom.app U p))
          (largeProetaleStructureBaseChange_units f U a))
    exact (congrArg (fun q =>
      (torsorAssociatedLineFrame.{u+1,u} (largeProetaleStructureRing X)
        (proetaleStructureUnitsTorsor X Q) q).val) he).trans
      (congrArg Subtype.val
        (torsorAssociatedLineFrame_equivariant.{u+1,u} (largeProetaleStructureRing X)
          (proetaleStructureUnitsTorsor X Q) a' (h.hom.app U p)))

/-- The map is defined from the given equivariant torsor map, not by
choosing an H¹ class or an isomorphism class of lines. -/
def proetaleTorsorAssociatedLineSemilinearMap :
    proetaleTorsorAssociatedLine Y P ⟶
      (SheafOfModules.pushforward (proetaleModuleRingMap f)).obj
        (proetaleTorsorAssociatedLine X Q) :=
  (proetaleTorsorAssociatedLineFrameFamily f P Q h hh).hom

theorem proetaleTorsorAssociatedLineSemilinearMap_value
    (U : Y.ProEtᵒᵖ) (p : P.carrier.obj.obj U)
    (s : (proetaleTorsorAssociatedLine Y P).val.obj U) :
    (proetaleTorsorAssociatedLineSemilinearMap f P Q h hh).val.app U s =
      (let r : (largeProetaleStructureRing X).obj.obj ((proetaleBaseChange f).op.obj U) :=
        (largeProetaleStructureBaseChange f).hom.app U
          (torsorAssociatedLineEvaluation.{u+1,u} (largeProetaleStructureRing Y)
            (proetaleStructureUnitsTorsor Y P) p s)
       let t : (proetaleTorsorAssociatedLine X Q).val.obj ((proetaleBaseChange f).op.obj U) :=
        (torsorAssociatedLineFrame.{u+1,u} (largeProetaleStructureRing X)
          (proetaleStructureUnitsTorsor X Q) (h.hom.app U p)).val
       r • t) :=
  (proetaleTorsorAssociatedLineFrameFamily f P Q h hh).hom_value p s

/-- Evaluating at the image torsor point gives exactly the ring pullback
of the source evaluation. -/
theorem proetaleTorsorAssociatedLineSemilinearMap_evaluation
    (U : Y.ProEtᵒᵖ) (p : P.carrier.obj.obj U)
    (s : (proetaleTorsorAssociatedLine Y P).val.obj U) :
    torsorAssociatedLineEvaluation.{u+1,u} (largeProetaleStructureRing X)
      (proetaleStructureUnitsTorsor X Q) (h.hom.app U p)
        ((proetaleTorsorAssociatedLineSemilinearMap f P Q h hh).val.app U s) =
      (largeProetaleStructureBaseChange f).hom.app U
        (torsorAssociatedLineEvaluation.{u+1,u} (largeProetaleStructureRing Y)
          (proetaleStructureUnitsTorsor Y P) p s) := by
  let e := torsorAssociatedLineEvaluation.{u+1,u} (largeProetaleStructureRing X)
    (proetaleStructureUnitsTorsor X Q) (h.hom.app U p)
  let r : (largeProetaleStructureRing X).obj.obj ((proetaleBaseChange f).op.obj U) :=
    (largeProetaleStructureBaseChange f).hom.app U
      (torsorAssociatedLineEvaluation.{u+1,u} (largeProetaleStructureRing Y)
        (proetaleStructureUnitsTorsor Y P) p s)
  have hvalue : ((proetaleTorsorAssociatedLineSemilinearMap f P Q h hh).val.app U s :
      (proetaleTorsorAssociatedLine X Q).val.obj ((proetaleBaseChange f).op.obj U)) = r • e.symm 1 :=
    proetaleTorsorAssociatedLineSemilinearMap_value f P Q h hh U p s
  exact (congrArg e hvalue).trans
    ((e.map_smul r (e.symm 1)).trans
      ((congrArg (fun z => r * z) (e.apply_symm_apply 1)).trans (mul_one r)))

theorem proetaleTorsorAssociatedLineSemilinearMap_frame
    (U : Y.ProEtᵒᵖ) (p : P.carrier.obj.obj U) :
    (proetaleTorsorAssociatedLineSemilinearMap f P Q h hh).val.app U
        (torsorAssociatedLineFrame.{u+1,u} (largeProetaleStructureRing Y)
          (proetaleStructureUnitsTorsor Y P) p).val =
      (torsorAssociatedLineFrame.{u+1,u} (largeProetaleStructureRing X)
        (proetaleStructureUnitsTorsor X Q) (h.hom.app U p)).val := by
  let eX := torsorAssociatedLineEvaluation.{u+1,u} (largeProetaleStructureRing X)
    (proetaleStructureUnitsTorsor X Q) (h.hom.app U p)
  let eY := torsorAssociatedLineEvaluation.{u+1,u} (largeProetaleStructureRing Y)
    (proetaleStructureUnitsTorsor Y P) p
  apply eX.injective
  exact (proetaleTorsorAssociatedLineSemilinearMap_evaluation f P Q h hh U p
    (torsorAssociatedLineFrame.{u+1,u} (largeProetaleStructureRing Y)
      (proetaleStructureUnitsTorsor Y P) p).val).trans
      ((congrArg ((largeProetaleStructureBaseChange f).hom.app U)
        (eY.apply_symm_apply 1)).trans
        (((largeProetaleStructureBaseChange f).hom.app U).hom.map_one.trans
          (eX.apply_symm_apply 1).symm))

end Ladic
