/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenComposition
public import Ladic.AdjunctionUnitCompositionComparison

/-! The geometric coefficient adjunction unit commutes with
inverse/direct-image composition for arbitrary module sheaves. This
preserves the canonical closed-boundary comparison under domain change,
rather than identifying only its target object's isomorphism class. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem largeCoefficientPullbackAdjunction_unit_comp
    (M : SheafOfModules.{u+1} (largeCoefficientRing Z K)) :
    (largeCoefficientPullbackAdjunction K g).unit.app M ≫
      (largeCoefficientPushforward K g).map
        ((largeCoefficientPullbackAdjunction K f).unit.app
          ((largeCoefficientPullback K g).obj M)) ≫
      (largeCoefficientPushforwardCompIso K f g).hom.app
        ((largeCoefficientPullback K f).obj ((largeCoefficientPullback K g).obj M)) ≫
      (largeCoefficientPushforward K (f ≫ g)).map
        ((largeCoefficientPullbackCompIso K f g).hom.app M) =
      (largeCoefficientPullbackAdjunction K (f ≫ g)).unit.app M := by
  have h := adjunctionUnit_rightComparison
    ((largeCoefficientPullbackAdjunction K g).comp
      (largeCoefficientPullbackAdjunction K f))
    (largeCoefficientPushforwardCompIso K f g)
    (largeCoefficientPullbackAdjunction K (f ≫ g)) M
  rw [Adjunction.comp_unit_app] at h
  exact (Category.assoc _ _ _).symm.trans h

end Ladic
