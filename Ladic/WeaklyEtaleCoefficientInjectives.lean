/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SliceModuleSumSheafAdjunction
public import Ladic.CoefficientOpenPullback

/-! Weakly etale inverse image preserves injectives, obtained from the
constructed all-arrow slice extension and the equivalence of the
pro-etale slice site with the source scheme's site.
-/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

instance largeCoefficientSliceRestriction_preservesInjectiveObjects (U : X.ProEt) :
    (largeCoefficientSliceRestriction K U).PreservesInjectiveObjects := by
  unfold largeCoefficientSliceRestriction
  letI : (SheafOfModules.overFunctor.{u + 1, u, u + 1, u + 1}
      (largeCoefficientRing X K) U).PreservesInjectiveObjects :=
    sliceModuleRestriction_preservesInjectiveObjects.{u + 1, u, u + 1, u + 1}
      U (largeCoefficientRing X K)
  let E := proetaleSliceModuleEquivalence.{u,u + 1,u + 1} U (ULift.{u + 1} K)
  letI : E.functor.IsEquivalence := E.isEquivalence_functor
  letI : E.functor.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_isEquivalence
  exact Functor.preservesInjectiveObjects_comp
    (SheafOfModules.overFunctor.{u + 1, u, u + 1, u + 1}
      (largeCoefficientRing X K) U) E.functor

instance largeCoefficientWeaklyEtalePullback_preservesInjectiveObjects
    (j : Y ⟶ X) [WeaklyEtale j] :
    (largeCoefficientPullback K j).PreservesInjectiveObjects where
  injective_obj {M} hM :=
    Injective.of_iso ((largeCoefficientSliceRestrictionIsoPullback K (ProEt.mk j)).app M)
      ((largeCoefficientSliceRestriction K (ProEt.mk j)).injective_obj_of_injective hM)

end Ladic
