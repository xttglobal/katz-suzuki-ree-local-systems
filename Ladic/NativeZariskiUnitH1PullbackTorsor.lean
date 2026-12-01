/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeZariskiUnitH1PullbackFiber
public import Ladic.AbelianTorsorDifference

/-! The cohomological pullback admits an equivariant map between its
original H1 fiber torsors. Consequently its transition units are
pullbacks of the original transition units. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) Ab.{u}) :=
  IsGrothendieckAbelian.hasExt _

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (x : Sheaf.H.{u,u} ((ringUnitsSheaf Y.sheaf)) 1)

/-- A map from the original H1 torsor to the direct image of the torsor
of the Ext-induced pullback class. -/
def nativeZariskiUnitH1PullbackTorsorMap :
    (sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).carrier ⟶
      ((Opens.map f.base).sheafPushforwardContinuous (Type u)
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (sheafH1FiberTorsor (ringUnitsSheaf X.sheaf)
          (nativeZariskiUnitCohomologyPullback f 1 x)).carrier :=
  nativeZariskiUnitH1PullbackFiberMap f x ≫
    ((Opens.map f.base).sheafPushforwardContinuous (Type u)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).map
      (nativeZariskiUnitH1PullbackPresentedHom f x).hom

theorem nativeZariskiUnitH1PullbackTorsorMap_equivariant (U : Y.Opensᵒᵖ)
    (a : ((ringUnitsSheaf Y.sheaf)).obj.obj U)
    (p : (sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).carrier.obj.obj U) :
    (nativeZariskiUnitH1PullbackTorsorMap f x).hom.app U
        ((sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).act a p) =
      (sheafH1FiberTorsor (ringUnitsSheaf X.sheaf)
        (nativeZariskiUnitCohomologyPullback f 1 x)).act
        ((nativeZariskiUnitBaseChange f).hom.app U a)
        ((nativeZariskiUnitH1PullbackTorsorMap f x).hom.app U p) :=
  (congrArg ((nativeZariskiUnitH1PullbackPresentedHom f x).hom.hom.app
    ((Opens.map f.base).op.obj U))
      (nativeZariskiUnitH1PullbackFiberMap_equivariant f x U a p)).trans
    ((nativeZariskiUnitH1PullbackPresentedHom f x).equivariant _ _)

/-- The H1 map carries torsor differences to the pullbacks of those
differences under the structural-unit map. -/
theorem nativeZariskiUnitH1PullbackTorsorMap_difference (U : Y.Opensᵒᵖ)
    (p q : (sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).carrier.obj.obj U) :
    (nativeZariskiUnitBaseChange f).hom.app U
        ((sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).difference p q) =
      (sheafH1FiberTorsor (ringUnitsSheaf X.sheaf)
        (nativeZariskiUnitCohomologyPullback f 1 x)).difference
        ((nativeZariskiUnitH1PullbackTorsorMap f x).hom.app U p)
        ((nativeZariskiUnitH1PullbackTorsorMap f x).hom.app U q) := by
  let P := sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x
  let Q := sheafH1FiberTorsor (ringUnitsSheaf X.sheaf)
    (nativeZariskiUnitCohomologyPullback f 1 x)
  exact (Q.difference_eq _ _ _
    ((nativeZariskiUnitH1PullbackTorsorMap_equivariant f x U (P.difference p q) p).symm.trans
      (congrArg ((nativeZariskiUnitH1PullbackTorsorMap f x).hom.app U) (P.difference_act p q)))).symm

/-- In regular-unit coordinates the preceding transition law is pullback
by the fiber-product projection. This is the coefficient-level Čech
naturality of the cohomological pullback. -/
theorem nativeZariskiUnitH1PullbackTorsorMap_transition_unit (U : Y.Opens)
    (p q : (sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).carrier.obj.obj (op U)) :
    ((sheafH1FiberTorsor (ringUnitsSheaf X.sheaf)
      (nativeZariskiUnitCohomologyPullback f 1 x)).difference
        ((nativeZariskiUnitH1PullbackTorsorMap f x).hom.app (op U) p)
        ((nativeZariskiUnitH1PullbackTorsorMap f x).hom.app (op U) q)).toMul =
      Units.map (f.app U).hom.toMonoidHom
        ((sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).difference p q).toMul :=
  (congrArg (fun a : ((ringUnitsSheaf X.sheaf)).obj.obj
      (op ((Opens.map f.base).obj U)) => a.toMul)
    (nativeZariskiUnitH1PullbackTorsorMap_difference f x (op U) p q)).symm

end Ladic
