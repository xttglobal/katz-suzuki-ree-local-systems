/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientUnitCompositeForwardNaturality

/-! A geometric cover isomorphism induces an isomorphism of unit direct
images. Both maps are the coefficient-unit forward maps; the inverse laws
follow from scheme composition, before cohomology. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem nativeUnitForward_congr
    {X Y Z : Scheme.{u}} (d e : X ⟶ Y) (q : Y ⟶ Z) (r : X ⟶ Z)
    (hd : d ≫ q = r) (he : e ≫ q = r) (h : d = e) :
    coefficientUnitCompositeForward L d q r hd =
      coefficientUnitCompositeForward L e q r he := by
  cases h
  rfl

def coefficientUnitCompositeForwardIso
    {X Y Z : Scheme.{u}} (e : X ≅ Y) (q : Y ⟶ Z) (r : X ⟶ Z)
    (h : e.hom ≫ q = r) :
    (largeCoefficientPushforward L q).obj
        (SheafOfModules.unit (largeCoefficientRing Y L)) ≅
      (largeCoefficientPushforward L r).obj
        (SheafOfModules.unit (largeCoefficientRing X L)) where
  hom := coefficientUnitCompositeForward L e.hom q r h
  inv := coefficientUnitCompositeForward L e.inv r q (by
    calc
      e.inv ≫ r = e.inv ≫ (e.hom ≫ q) := congrArg (fun f => e.inv ≫ f) h.symm
      _ = q := by simp only [Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [coefficientUnitCompositeForward_comp]
    exact (nativeUnitForward_congr L _ _ q q _ (Category.id_comp q)
      e.inv_hom_id).trans (coefficientUnitCompositeForward_id L q)
  inv_hom_id := by
    rw [coefficientUnitCompositeForward_comp]
    exact (nativeUnitForward_congr L _ _ r r _ (Category.id_comp r)
      e.hom_inv_id).trans (coefficientUnitCompositeForward_id L r)

end Ladic
