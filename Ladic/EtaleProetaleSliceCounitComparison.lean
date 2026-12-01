/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.EtaleProetaleSliceInclusion
import Ladic.AdjunctionCounitEquivalenceSquare
import Ladic.SliceBaseChange
import Mathlib.CategoryTheory.Sites.Pullback

/-! The small-etale/proetale slice square identifies counits on the
slice with counits on the covering scheme. The square is constructed
from the site functors. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def etaleProetaleSliceDirectImageSquare {X : Scheme.{u}} (U : X.Etale)
    (A : Type*) [Category* A] :
    (Over.post (etaleToProetale X)).sheafPushforwardContinuous A
        ((smallEtaleTopology X).over U)
        ((ProEt.topology X).over ((etaleToProetale X).obj U)) ⋙
      (etaleSliceSheafEquivalence U A).functor ≅
    (proetaleSliceSheafEquivalence ((etaleToProetale X).obj U) A).functor ⋙
      (etaleToProetale U.left).sheafPushforwardContinuous A
        (smallEtaleTopology U.left) (ProEt.topology U.left) := Iso.refl _

theorem etaleProetaleSlice_counit_isIso {X : Scheme.{u}} (U : X.Etale)
    (N : Sheaf ((ProEt.topology X).over ((etaleToProetale X).obj U))
      (Type (u+1)))
    [IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale U.left)
      (Type (u+1)) (smallEtaleTopology U.left) (ProEt.topology U.left)).counit.app
      ((proetaleSliceSheafEquivalence ((etaleToProetale X).obj U)
        (Type (u+1))).functor.obj N))] :
    IsIso ((Functor.sheafAdjunctionContinuous (Over.post (etaleToProetale X))
      (Type (u+1)) ((smallEtaleTopology X).over U)
      ((ProEt.topology X).over ((etaleToProetale X).obj U))).counit.app N) :=
  adjunctionCounit_isIso_of_equivalenceSquare
    (etaleSliceSheafEquivalence U (Type (u+1)))
    (proetaleSliceSheafEquivalence ((etaleToProetale X).obj U) (Type (u+1)))
    (Functor.sheafAdjunctionContinuous (Over.post (etaleToProetale X))
      (Type (u+1)) ((smallEtaleTopology X).over U)
      ((ProEt.topology X).over ((etaleToProetale X).obj U)))
    (Functor.sheafAdjunctionContinuous (etaleToProetale U.left)
      (Type (u+1)) (smallEtaleTopology U.left) (ProEt.topology U.left))
    (etaleProetaleSliceDirectImageSquare U (Type (u+1))) N

end Ladic
