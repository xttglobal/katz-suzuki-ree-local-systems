/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLineFrameClass
import Ladic.NativeZariskiPicardCohomologyPullback

/-! Structural-unit equivariant pullback of the frame sheaf. Canonical H1
fiber maps and associated line recovery construct the map; scheme-module
pullback identifies its target with the pullback line. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
universe u
local instance nativeFramePullbackHasExt (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) Ab.{u}) :=
  IsGrothendieckAbelian.hasExt _

def nativeGeometricLineFrameAssociatedLineIso (X : Scheme.{u}) (L : NativeGeometricLine X) :
    nativeZariskiHOneAssociatedLine X
      (nativeSheafHOneTorsorClass (ringUnitsSheaf X.sheaf)
        (nativeGeometricLineFrameTorsor X L)) ≅ L.val := by
  let q := L.property.choose
  let hq := L.property.choose_spec.1
  let hI := L.property.choose_spec.2
  letI := hq
  exact torsorAssociatedLineIsoOfHom X.sheaf
    (nativeSheafHOneTorsorClassHom (ringUnitsSheaf X.sheaf)
      (nativeGeometricLineFrameTorsor X L)) ≪≫
    moduleFrameTorsorAssociatedLineIso X.sheaf L.val
      (nativeRankOneModuleTrivializations X L.val q hI)

def nativeGeometricLineFramePullbackAssociatedIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) (L : NativeGeometricLine Y) :
    nativeZariskiHOneAssociatedLine X (nativeZariskiUnitCohomologyPullback f 1
      (nativeSheafHOneTorsorClass (ringUnitsSheaf Y.sheaf)
        (nativeGeometricLineFrameTorsor Y L))) ≅
      (nativeGeometricLinePullback f L).val :=
  (nativeZariskiHOneAssociatedLinePullbackIso f _).symm ≪≫
    (Scheme.Modules.pullback f).mapIso (nativeGeometricLineFrameAssociatedLineIso Y L)

def nativeGeometricLineFramePullbackPostHom {X Y : Scheme.{u}}
    (f : X ⟶ Y) (L : NativeGeometricLine Y) :
    AbelianSheafTorsor.Hom
      (sheafH1FiberTorsor (ringUnitsSheaf X.sheaf) (nativeZariskiUnitCohomologyPullback f 1
        (nativeSheafHOneTorsorClass (ringUnitsSheaf Y.sheaf)
          (nativeGeometricLineFrameTorsor Y L))))
      (nativeGeometricLineFrameTorsor X (nativeGeometricLinePullback f L)) := by
  let Q := sheafH1FiberTorsor (ringUnitsSheaf X.sheaf)
    (nativeZariskiUnitCohomologyPullback f 1
      (nativeSheafHOneTorsorClass (ringUnitsSheaf Y.sheaf)
        (nativeGeometricLineFrameTorsor Y L)))
  let h := torsorAssociatedLineFrameHom X.sheaf Q
  let e := nativeGeometricLineFramePullbackAssociatedIso f L
  exact {
    hom := h.hom ≫ moduleLineFrameIsoMap X.sheaf e
    equivariant := fun {U} a x =>
      (congrArg ((moduleLineFrameIsoMap X.sheaf e).hom.app U) (h.equivariant a x)).trans
        (moduleLineFrameIsoMap_equivariant X.sheaf e U a.toMul (h.hom.hom.app U x)) }

def nativeGeometricLineFramePullbackMap {X Y : Scheme.{u}}
    (f : X ⟶ Y) (L : NativeGeometricLine Y) :
    (nativeGeometricLineFrameTorsor Y L).carrier ⟶
      (TopCat.Sheaf.pushforward (Type u) f.base).obj
        (nativeGeometricLineFrameTorsor X (nativeGeometricLinePullback f L)).carrier :=
  (nativeSheafHOneTorsorClassHom (ringUnitsSheaf Y.sheaf)
      (nativeGeometricLineFrameTorsor Y L)).hom ≫
    nativeZariskiUnitH1PullbackTorsorMap f _ ≫
      (TopCat.Sheaf.pushforward (Type u) f.base).map
        (nativeGeometricLineFramePullbackPostHom f L).hom

theorem nativeGeometricLineFramePullbackMap_equivariant {X Y : Scheme.{u}}
    (f : X ⟶ Y) (L : NativeGeometricLine Y) (U : Y.Opensᵒᵖ)
    (a : (ringUnitsSheaf Y.sheaf).obj.obj U)
    (x : (nativeGeometricLineFrameTorsor Y L).carrier.obj.obj U) :
    (nativeGeometricLineFramePullbackMap f L).hom.app U
        ((nativeGeometricLineFrameTorsor Y L).act a x) =
      (nativeGeometricLineFrameTorsor X (nativeGeometricLinePullback f L)).act
        ((nativeZariskiUnitBaseChange f).hom.app U a)
        ((nativeGeometricLineFramePullbackMap f L).hom.app U x) := by
  let P := nativeGeometricLineFrameTorsor Y L
  let c := nativeSheafHOneTorsorClassHom (ringUnitsSheaf Y.sheaf) P
  let v := nativeZariskiUnitH1PullbackTorsorMap f (nativeSheafHOneTorsorClass (ringUnitsSheaf Y.sheaf) P)
  let h := nativeGeometricLineFramePullbackPostHom f L
  change h.hom.hom.app _ (v.hom.app U (c.hom.hom.app U (P.act a x))) =
    _
  exact (congrArg (fun z => h.hom.hom.app _ (v.hom.app U z)) (c.equivariant a x)).trans
    ((congrArg (h.hom.hom.app _)
      (nativeZariskiUnitH1PullbackTorsorMap_equivariant f _ U a (c.hom.hom.app U x))).trans
        (h.equivariant ((nativeZariskiUnitBaseChange f).hom.app U a)
          (v.hom.app U (c.hom.hom.app U x))))

end Ladic
