/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.FunctionField

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

/-- Restriction to a nonempty open integral chart identifies function fields.
The map is the stalk map at the generic point. -/
def functionFieldEquivOfOpenImmersion {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (i : X ⟶ Y) [IsOpenImmersion i] :
    Y.functionField ≃+* X.functionField :=
  ((eqToIso (congrArg Y.presheaf.stalk
      (genericPoint_eq_of_isOpenImmersion i).symm)) ≪≫
    asIso (i.stalkMap (genericPoint X))).commRingCatIsoToRingEquiv

/-- Send an affine chart function to its germ in the ambient function field. -/
def affineChartToFunctionField {R : CommRingCat.{u}} [IsDomain R]
    {X : Scheme.{u}} [IsIntegral X]
    (i : Spec R ⟶ X) [hi : IsOpenImmersion i] : R →+* X.functionField :=
  (functionFieldEquivOfOpenImmersion i).symm.toRingHom.comp
    (algebraMap R (Spec R).functionField)

/-- An affine open chart identifies the ambient function field with any
specified fraction field of the chart ring. -/
def functionFieldEquivOfAffineChart {R : CommRingCat.{u}} {K : Type u} [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} [IsIntegral X]
    (i : Spec R ⟶ X) [hi : IsOpenImmersion i] : X.functionField ≃+* K :=
  (functionFieldEquivOfOpenImmersion i).trans
    (IsFractionRing.ringEquivOfRingEquiv (K := (Spec R).functionField)
      (L := K) (RingEquiv.refl R))

theorem functionFieldEquivOfAffineChart_germ {R : CommRingCat.{u}} {K : Type u}
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} [IsIntegral X]
    (i : Spec R ⟶ X) [hi : IsOpenImmersion i] (r : R) :
    functionFieldEquivOfAffineChart (K := K) i (affineChartToFunctionField i r) =
      algebraMap R K r := by
  simp only [functionFieldEquivOfAffineChart, affineChartToFunctionField,
    RingEquiv.trans_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl R) r

end Ladic
