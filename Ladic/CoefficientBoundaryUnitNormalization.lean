/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientClosedComparison
public import Ladic.CoefficientPullback

/-! The boundary comparison on the coefficient unit, normalized by the
pullback-unit isomorphism, factors the forward coefficient section map.
This retains the canonical cokernel projection. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem largeCoefficientPullbackUnitIso_forward :
    (largeCoefficientPullbackAdjunction L i).unit.app
        (SheafOfModules.unit (largeCoefficientRing X L)) ≫
      (largeCoefficientPushforward L i).map
        (largeCoefficientPullbackUnitIso L i).hom =
    SheafOfModules.unitToPushforwardObjUnit
      (coefficientBaseChange i (ULift.{u+1} L)) := by
  letI : (SheafOfModules.pushforward.{u+1}
      (coefficientBaseChange i (ULift.{u+1} L))).IsRightAdjoint :=
    largeCoefficientPushforward_isRightAdjoint L i
  change (SheafOfModules.pullbackPushforwardAdjunction.{u+1}
      (coefficientBaseChange i (ULift.{u+1} L))).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit
          (coefficientBaseChange i (ULift.{u+1} L))) = _
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

variable {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  (h : Disjoint (Set.range j) (Set.range i))

theorem largeCoefficientBoundaryUnit_normalized_factor :
    (largeCoefficientOpenBoundaryProjection L j).app
        (SheafOfModules.unit (largeCoefficientRing X L)) ≫
      (largeCoefficientDisjointBoundaryComparison L j i h).app
        (SheafOfModules.unit (largeCoefficientRing X L)) ≫
      (largeCoefficientPushforward L i).map
        (largeCoefficientPullbackUnitIso L i).hom =
    SheafOfModules.unitToPushforwardObjUnit
      (coefficientBaseChange i (ULift.{u+1} L)) := by
  rw [← Category.assoc, largeCoefficientDisjointBoundaryComparison_factor]
  exact largeCoefficientPullbackUnitIso_forward L i

end Ladic
