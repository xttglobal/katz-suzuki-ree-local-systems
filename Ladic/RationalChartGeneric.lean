/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartFunctionField
public import Ladic.SchemeCurveExtension
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Morphisms from an integral affine chart to a separated scheme are
determined by their map on a specified fraction field. The rational chart
K[t,1/Q] uses its concrete inclusion in K(t). -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
universe u

set_option backward.isDefEq.respectTransparency false in
theorem hom_eq_of_fractionField_eq {R : CommRingCat.{u}} [IsDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    {Y : Scheme.{u}} [Y.IsSeparated] (f g : Spec R ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ g) : f = g := by
  let e := IsFractionRing.ringEquivOfRingEquiv
    (K := (Spec R).functionField) (L := F) (RingEquiv.refl R)
  let E := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have he : CommRingCat.ofHom (algebraMap R (Spec R).functionField) ≫
      CommRingCat.ofHom e.toRingHom = CommRingCat.ofHom (algebraMap R F) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl R)
  have hE : E.hom ≫ (Spec R).fromSpecStalk (genericPoint (Spec R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) := by
    rw [Spec.fromSpecStalk_eq']
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Spec R).functionField)) = _
    rw [← Spec.map_comp, he]
  apply hom_eq_of_generic_eq
  apply (cancel_epi E.hom).mp
  simpa only [← Category.assoc, hE] using h

theorem rationalChart_hom_ext {K : Type u} [Field K] (Q : K[X]) (hQ : Q ≠ 0)
    {Y : Scheme.{u}} [Y.IsSeparated]
    (f g : Spec (.of (rationalChartRing Q)) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (rationalChartToFunctionField Q hQ)) ≫ f =
      Spec.map (CommRingCat.ofHom (rationalChartToFunctionField Q hQ)) ≫ g) : f = g := by
  letI := Localization.Away.isDomain hQ
  letI : Algebra (rationalChartRing Q) (RatFunc K) :=
    (rationalChartToFunctionField Q hQ).toAlgebra
  letI : IsScalarTower K[X] (rationalChartRing Q) (RatFunc K) :=
    IsScalarTower.of_algebraMap_eq (fun p =>
      (rationalChartToFunctionField_polynomial Q hQ p).symm)
  letI : IsFractionRing (rationalChartRing Q) (RatFunc K) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers Q) (rationalChartRing Q) (RatFunc K)
  exact hom_eq_of_fractionField_eq (F := RatFunc K) f g h

end Ladic
