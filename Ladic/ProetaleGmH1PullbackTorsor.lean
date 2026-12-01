/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmH1PullbackFiber
public import Ladic.AbelianTorsorDifference

/-! The cohomological pullback admits an equivariant map between its
original H1 fiber torsors. Consequently its transition units are
pullbacks of the original transition units. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1)

/-- A map from the original H1 torsor to the direct image of the torsor
of the Ext-induced pullback class. -/
def proetaleGmH1PullbackTorsorMap :
    (proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).carrier ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous (Type (u+1))
        (ProEt.topology Y) (ProEt.topology X)).obj
        (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X)
          (proetaleGmCohomologyPullback f 1 x)).carrier :=
  proetaleGmH1PullbackFiberMap f x ≫
    ((proetaleBaseChange f).sheafPushforwardContinuous (Type (u+1))
      (ProEt.topology Y) (ProEt.topology X)).map
      (proetaleGmH1PullbackPresentedHom f x).hom

theorem proetaleGmH1PullbackTorsorMap_equivariant (U : Y.ProEtᵒᵖ)
    (a : (largeProetaleMultiplicativeGroup Y).obj.obj U)
    (p : (proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).carrier.obj.obj U) :
    (proetaleGmH1PullbackTorsorMap f x).hom.app U
        ((proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).act a p) =
      (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X)
        (proetaleGmCohomologyPullback f 1 x)).act
        ((proetaleGmBaseChange f).hom.app U a)
        ((proetaleGmH1PullbackTorsorMap f x).hom.app U p) :=
  (congrArg ((proetaleGmH1PullbackPresentedHom f x).hom.hom.app
    ((proetaleBaseChange f).op.obj U))
      (proetaleGmH1PullbackFiberMap_equivariant f x U a p)).trans
    ((proetaleGmH1PullbackPresentedHom f x).equivariant _ _)

/-- The H1 map carries torsor differences to the pullbacks of those
differences under the structural-unit map. -/
theorem proetaleGmH1PullbackTorsorMap_difference (U : Y.ProEtᵒᵖ)
    (p q : (proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).carrier.obj.obj U) :
    (proetaleGmBaseChange f).hom.app U
        ((proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).difference p q) =
      (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X)
        (proetaleGmCohomologyPullback f 1 x)).difference
        ((proetaleGmH1PullbackTorsorMap f x).hom.app U p)
        ((proetaleGmH1PullbackTorsorMap f x).hom.app U q) := by
  let P := proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x
  let Q := proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X)
    (proetaleGmCohomologyPullback f 1 x)
  exact (Q.difference_eq _ _ _
    ((proetaleGmH1PullbackTorsorMap_equivariant f x U (P.difference p q) p).symm.trans
      (congrArg ((proetaleGmH1PullbackTorsorMap f x).hom.app U) (P.difference_act p q)))).symm

/-- In regular-unit coordinates the preceding transition law is pullback
by the fiber-product projection. This is the coefficient-level Čech
naturality of the cohomological pullback. -/
theorem proetaleGmH1PullbackTorsorMap_transition_unit (U : Y.ProEt)
    (p q : (proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).carrier.obj.obj (op U)) :
    ((proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X)
      (proetaleGmCohomologyPullback f 1 x)).difference
        ((proetaleGmH1PullbackTorsorMap f x).hom.app (op U) p)
        ((proetaleGmH1PullbackTorsorMap f x).hom.app (op U) q)).down.toMul =
      Units.map (pullback.fst U.hom f).appTop.hom.toMonoidHom
        ((proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).difference p q).down.toMul :=
  (congrArg (fun a : (largeProetaleMultiplicativeGroup X).obj.obj
      (op ((proetaleBaseChange f).obj U)) => a.down.toMul)
    (proetaleGmH1PullbackTorsorMap_difference f x (op U) p q)).symm

end Ladic
