/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiTensorMap
public import Ladic.ModuleLineFrameIsoMap

/-! The tensor comparison sends tensor frames to frames. This proves
local bijectivity without a universe-monoidal comparison. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

variable (X : Scheme.{u})
  (P Q T : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
  (b : moduleTensor (R := (largeProetaleStructureRing X).obj)
    (proetaleTorsorAssociatedLine X P) (proetaleTorsorAssociatedLine X Q) ⟶
      proetaleTorsorAssociatedLine X T) [IsIso b]

theorem gmTorsorZariskiTensorMap_bijective_of_points (U : X.Opens)
    (p : P.carrier.obj.obj (op (ProEt.mk U.ι)))
    (q : Q.carrier.obj.obj (op (ProEt.mk U.ι))) :
    Function.Bijective ((gmTorsorZariskiTensorMap X P Q T b).val.app (op U)) := by
  let O := largeProetaleStructureRing X
  let MP := proetaleTorsorAssociatedLine X P
  let MQ := proetaleTorsorAssociatedLine X Q
  let MT := proetaleTorsorAssociatedLine X T
  let zp := torsorAssociatedLineFrame.{u+1,u} O (proetaleStructureUnitsTorsor X P) p
  let zq := torsorAssociatedLineFrame.{u+1,u} O (proetaleStructureUnitsTorsor X Q) q
  let z := moduleTensorLineFrame.{u+1,u} O MP MQ (ProEt.mk U.ι) zp zq
  let np := gmTorsorZariskiFrame X P U p
  let nq := gmTorsorZariskiFrame X Q U q
  let n := moduleTensorLineFrame.{u,u} X.sheaf (gmTorsorZariskiModule X P)
    (gmTorsorZariskiModule X Q) U np nq
  let φ := gmTorsorZariskiTensorMap X P Q T b
  have hp : gmTorsorZariskiSectionEquiv X P U np.val = zp.val :=
    (gmTorsorZariskiSectionEquiv X P U).apply_symm_apply _
  have hq : gmTorsorZariskiSectionEquiv X Q U nq.val = zq.val :=
    (gmTorsorZariskiSectionEquiv X Q U).apply_symm_apply _
  have hn : gmTorsorZariskiSectionEquiv X T U (φ.val.app (op U) n.val) =
      b.val.app (op (ProEt.mk U.ι)) z.val := by
    have hnval := moduleTensorLineFrame_val.{u,u} X.sheaf
      (gmTorsorZariskiModule X P) (gmTorsorZariskiModule X Q) U np nq
    have hzval := moduleTensorLineFrame_val.{u+1,u} O MP MQ (ProEt.mk U.ι) zp zq
    change n.val = _ at hnval
    change z.val = _ at hzval
    have hcoords := congrArg₂
      (fun (a : MP.val.obj (op (ProEt.mk U.ι)))
          (c : MQ.val.obj (op (ProEt.mk U.ι))) =>
        moduleLineTensorSection.{u+1,u} O MP MQ (op (ProEt.mk U.ι)) a c) hp hq
    exact (congrArg (fun a => gmTorsorZariskiSectionEquiv X T U (φ.val.app (op U) a))
      hnval).trans
      ((congrArg (gmTorsorZariskiSectionEquiv X T U)
        (gmTorsorZariskiTensorMap_tmul X P Q T b U np.val nq.val)).trans
        ((gmTorsorZariskiTensorBilinear_coordinate X P Q T b U np.val nq.val).trans
          ((congrArg (fun a => b.val.app (op (ProEt.mk U.ι)) a) hcoords).trans
            (congrArg (fun a => b.val.app (op (ProEt.mk U.ι)) a) hzval.symm))))
  have htarget : IsModuleFrame (R := Γ(X, U)) (φ.val.app (op U) n.val) := by
    apply gmTorsorZariskiSection_isFrame X T U
    exact (congrArg
      (fun a : MT.val.obj (op (ProEt.mk U.ι)) =>
        IsModuleFrame (R := O.obj.obj (op (ProEt.mk U.ι))) a) hn).mpr
      ((isSheafModuleFrame_map_iso O (asIso b) z.property).self O MT)
  exact linearMap_bijective_of_frame_image (φ.val.app (op U)).hom n.val
    (n.property.self X.sheaf _) htarget

end Ladic
