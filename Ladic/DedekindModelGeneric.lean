/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeCurveExtension
public import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u

theorem dedekindSpec_stalk_valuation (R : CommRingCat.{u}) [IsDedekindDomain R]
    (x : Spec R) : ValuationRing ((Spec R).presheaf.stalk x) := by
  by_cases hx : x = genericPoint (Spec R)
  · subst x
    letI : Field ((Spec R).presheaf.stalk (genericPoint (Spec R))) :=
      inferInstanceAs (Field (Spec R).functionField)
    infer_instance
  · have hp : x.asIdeal ≠ ⊥ := by
      intro hp
      apply hx
      rw [genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hp
    letI : Algebra R ((Spec R).presheaf.stalk x) := (StructureSheaf.toStalk R x).hom.toAlgebra
    letI : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R x
    letI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp
      ((Spec R).presheaf.stalk x)
    infer_instance

def fractionGenericIso (R : CommRingCat.{u}) (K : Type u) [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] : Spec (.of K) ≅ Spec (Spec R).functionField :=
  Scheme.Spec.mapIso (IsFractionRing.ringEquivOfRingEquiv
    (K := (Spec R).functionField) (L := K) (RingEquiv.refl R)).toCommRingCatIso.op

set_option backward.isDefEq.respectTransparency false in
theorem fractionGenericIso_chart (R : CommRingCat.{u}) (K : Type u) [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    (fractionGenericIso R K).hom ≫ (Spec R).fromSpecStalk (genericPoint (Spec R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
  change Spec.map (CommRingCat.ofHom (IsFractionRing.ringEquivOfRingEquiv
    (K := (Spec R).functionField) (L := K) (RingEquiv.refl R)).toRingHom) ≫ _ = _
  rw [Spec.fromSpecStalk_eq', ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl R)

end Ladic
