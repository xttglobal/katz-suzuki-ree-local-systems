/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitBranchCompletedReciprocalCoordinate

/-! The coefficient constants in the normalized infinity stalk retain
the same geometric constants in its original Laurent completion. This
supplies the coefficient condition for the completed field lift. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option autoImplicit false

def actualRationalInfinityConstantGerm (n : ℕ) (c : LaurentTower.Constants n) :
    (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n) :=
  Ladic.identifiedChartStalkCoordinate (baseCoordinateChart n true)
    ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩ (C c)

private theorem inverseChartGeneric (n : ℕ) :
    Spec.map (CommRingCat.ofHom ((baseCoordinateFieldEquiv n true).symm.toRingHom.comp
      (algebraMap (PolynomialBase n) (Base n)))) ≫ baseCoordinateChart n true =
        baseGenericPoint n := by
  let σ := (baseCoordinateFieldEquiv n true).toRingEquiv
  have hσ : CommRingCat.ofHom σ.toRingHom ≫
      CommRingCat.ofHom σ.symm.toRingHom = 𝟙 (CommRingCat.of (Base n)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact σ.symm_apply_apply x
  calc
    _ = Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
          baseCoordinateChart n true) := by
            rw [← Category.assoc, ← Spec.map_comp]
            rfl
    _ = Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ baseGenericPoint n) :=
      congrArg (fun f => Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ f)
        (baseCoordinateChart_generic n true)
    _ = _ := by
      rw [← Category.assoc, ← Spec.map_comp, hσ, Spec.map_id, Category.id_comp]

theorem actualRationalInfinityConstantGerm_field (n : ℕ) (c : LaurentTower.Constants n) :
    baseFunctionFieldEquiv n
      (algebraMap ((gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n))
        (gluedBaseScheme n).functionField (actualRationalInfinityConstantGerm n c)) =
      algebraMap (LaurentTower.Constants n) (Base n) c := by
  have h := Ladic.identifiedChartStalkCoordinate_fractionField
    (baseCoordinateChart n true) (baseFunctionFieldEquiv n)
    (baseCoordinateFieldEquiv n true).symm.toRingEquiv (inverseChartGeneric n)
    ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩
    (C c : PolynomialBase n)
  refine h.trans ?_
  rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  exact (baseCoordinateFieldEquiv n true).symm.commutes c

theorem originalOrbitNormalizedStalkGenericMap {n : ℕ} (hn : 1 ≤ n)
    (r : (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n)) :
    reeFullMarkedGenericEmbedding n
      (algebraMap ((gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)))
        (gluedBaseScheme n).functionField (originalOrbitMarkedStalkRingEquiv hn r)) =
      reeQuotientFieldEmbedding n (originalOrbitBranchNormalizedBaseHom hn
        (baseFunctionFieldEquiv n
          (algebraMap ((gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n))
            (gluedBaseScheme n).functionField r))) := by
  let E := originalOrbitBranchNormalizedCurve hn
  have hg : E.hom (genericPoint (gluedBaseScheme n)) = genericPoint (gluedBaseScheme n) :=
    genericPoint_eq_of_isOpenImmersion E.hom
  have hfield := Ladic.identifiedGeneric_functionFieldMap (baseFunctionFieldEquiv n)
    E.hom hg (originalOrbitBranchNormalizedBaseHom hn)
    (originalOrbitBranchNormalizedCurve_generic hn)
  have hstalk := RingHom.congr_fun (Ladic.functionFieldMap_stalkAt E.hom hg
    (reeQuotientCurve n (markedPoint n)) (baseInfinityPoint n)
    (originalOrbitBranchNormalizedCurve_wild hn)) r
  change Ladic.functionFieldMap E.hom hg
      (algebraMap ((gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n))
        (gluedBaseScheme n).functionField r) =
    algebraMap ((gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)))
      (gluedBaseScheme n).functionField
      (Ladic.stalkMapAt E.hom (reeQuotientCurve n (markedPoint n)) (baseInfinityPoint n)
        (originalOrbitBranchNormalizedCurve_wild hn) r) at hstalk
  have he := RingHom.congr_fun (reeQuotientFunctionFieldMap_comparison n)
    (Ladic.functionFieldMap E.hom hg
      (algebraMap ((gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n))
        (gluedBaseScheme n).functionField r))
  change reeFullMarkedGenericEmbedding n
    (algebraMap ((gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)))
      (gluedBaseScheme n).functionField
      (Ladic.stalkMapAt E.hom (reeQuotientCurve n (markedPoint n)) (baseInfinityPoint n)
        (originalOrbitBranchNormalizedCurve_wild hn) r)) = _
  exact (congrArg (reeFullMarkedGenericEmbedding n) hstalk.symm).trans
    (he.trans (congrArg (reeQuotientFieldEmbedding n) (RingHom.congr_fun hfield _)))

theorem originalOrbitInfinityStalkLaurentEmbedding_constant {n : ℕ} (hn : 1 ≤ n)
    (c : LaurentTower.Constants n) :
    (originalOrbitInfinityStalkLaurentEmbedding hn
      (actualRationalInfinityConstantGerm n c)).val =
        algebraMap (LaurentTower.Constants n) (LaurentTower.Base n) c := by
  have h := originalOrbitNormalizedStalkGenericMap hn (actualRationalInfinityConstantGerm n c)
  rw [actualRationalInfinityConstantGerm_field] at h
  have hc : originalOrbitBranchNormalizedBaseHom hn
      (algebraMap (LaurentTower.Constants n) (Base n) c) =
      algebraMap (LaurentTower.Constants n) (Base n) c := by
    change originalReeOrbitSumCoordinateChange n
      (baseCoordinateTranslation n (-originalOrbitTameValue hn)
        (algebraMap (LaurentTower.Constants n) (Base n) c)) = _
    rw [AlgEquiv.commutes, AlgEquiv.commutes]
  rw [hc, AlgHom.commutes] at h
  have hc' : ((algebraMap (LaurentTower.Constants n) (embeddedField n) c :
      embeddedField n) : LaurentTower.Extension n) =
      algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
        (algebraMap (LaurentTower.Constants n) (LaurentTower.Base n) c) := by
    rw [IsScalarTower.algebraMap_apply (LaurentTower.Constants n) (Base n) (embeddedField n)]
    change algebraMap (Base n) (LaurentTower.Extension n)
      (algebraMap (LaurentTower.Constants n) (Base n) c) = _
    rw [IsScalarTower.algebraMap_apply (Base n) (LaurentTower.Base n) (LaurentTower.Extension n)]
    apply congrArg (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n))
    rw [IsScalarTower.algebraMap_apply (LaurentTower.Constants n) (PolynomialBase n) (Base n)]
    rw [← Polynomial.C_eq_algebraMap, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (PolynomialBase n) (Base n) (LaurentTower.Base n),
      Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C]
  apply (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)).injective
  rw [originalOrbitInfinityStalkLaurentEmbedding_originalMap,
    reeFullQuotientGenericLaurentBaseEmbedding_commutes]
  exact (congrArg (fun z : embeddedField n => (z : LaurentTower.Extension n)) h).trans hc'

end Ree.RationalEquationField
