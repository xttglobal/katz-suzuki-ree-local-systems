/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeGenericAutomorphism
public import Ladic.SchemeFunctionFieldChart

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u

theorem open_stalk_valuation {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (i : X ⟶ Y) [IsOpenImmersion i]
    (hY : ∀ y : Y, ValuationRing (Y.presheaf.stalk y)) (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  letI := hY (i x)
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  exact e.surjective.valuationRing e.toRingHom

def openGenericIso {X Y U : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (i : X ⟶ Y) [IsOpenImmersion i] (d : U ≅ Spec Y.functionField) :
    U ≅ Spec X.functionField :=
  d ≪≫ (Scheme.Spec.mapIso (functionFieldEquivOfOpenImmersion i).toCommRingCatIso.op).symm

set_option backward.isDefEq.respectTransparency false in
theorem openGenericIso_chart {X Y U : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (i : X ⟶ Y) [IsOpenImmersion i] (d : U ≅ Spec Y.functionField) :
    ((openGenericIso i d).hom ≫ X.fromSpecStalk (genericPoint X)) ≫ i =
      d.hom ≫ Y.fromSpecStalk (genericPoint Y) := by
  let e := Scheme.Spec.mapIso (functionFieldEquivOfOpenImmersion i).toCommRingCatIso.op
  have he : e.hom ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ i := by
    have h := functionFieldMap_fromSpecStalk i (genericPoint_eq_of_isOpenImmersion i)
    rw [functionFieldMap_open] at h
    exact h
  change ((d.hom ≫ e.inv) ≫ _) ≫ i = _
  rw [Category.assoc, Category.assoc, ← he, e.inv_hom_id_assoc]

end Ladic
