/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ActualRationalInfinityStalkCoordinate
import Ree.OriginalOrbitBranchMarkedStalkTransport
import Ree.OriginalBranchNormalizedLaurentError
import Ladic.FunctionFieldMapStalkAt

/-! The inverse-chart coordinate in the canonical infinity stalk maps to
(tau-beta)^(-1) in the same original marked completion. This retains the
scheme pullback and its original Laurent map. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option autoImplicit false

def originalOrbitBranchNormalizedBaseHom {n : ℕ} (hn : 1 ≤ n) : Base n →+* Base n :=
  (originalReeOrbitSumCoordinateChange n).toRingHom.comp
    (baseCoordinateTranslation n (-originalOrbitTameValue hn)).toRingHom

theorem originalOrbitBranchNormalizedCurve_generic {n : ℕ} (hn : 1 ≤ n) :
    baseGenericPoint n ≫ (originalOrbitBranchNormalizedCurve hn).hom =
      Spec.map (CommRingCat.ofHom (originalOrbitBranchNormalizedBaseHom hn)) ≫
        baseGenericPoint n := by
  let s := originalReeOrbitSumCoordinateChange n
  let t := baseCoordinateTranslation n (-originalOrbitTameValue hn)
  have hs : baseGenericPoint n ≫ (originalReeOrbitSumCoordinateCurve n).hom =
      Spec.map (CommRingCat.ofHom s.toRingHom) ≫ baseGenericPoint n :=
    baseRationalAutomorphism_generic n s
  have ht : baseGenericPoint n ≫ (baseTranslationAutomorphism n
      (-originalOrbitTameValue hn)).hom =
        Spec.map (CommRingCat.ofHom t.toRingHom) ≫ baseGenericPoint n :=
    baseRationalAutomorphism_generic n t
  have hc : CommRingCat.ofHom t.toRingHom ≫ CommRingCat.ofHom s.toRingHom =
      CommRingCat.ofHom (originalOrbitBranchNormalizedBaseHom hn) := rfl
  change baseGenericPoint n ≫ ((originalReeOrbitSumCoordinateCurve n).hom ≫
    (baseTranslationAutomorphism n (-originalOrbitTameValue hn)).hom) = _
  rw [← Category.assoc, hs, Category.assoc, ht, ← Category.assoc,
    ← Spec.map_comp, hc]

theorem originalOrbitBranchNormalizedBaseHom_X {n : ℕ} (hn : 1 ≤ n) :
    reeQuotientFieldEmbedding n (originalOrbitBranchNormalizedBaseHom hn RatFunc.X) =
      originalReeOrbitSum n -
        algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn) := by
  have ht : baseCoordinateTranslation n (-originalOrbitTameValue hn) RatFunc.X =
      RatFunc.X - algebraMap (LaurentTower.Constants n) (Base n) (originalOrbitTameValue hn) := by
    have h := baseCoordinateTranslation_polynomial n (-originalOrbitTameValue hn)
      (X : PolynomialBase n)
    simp only [RatFunc.algebraMap_X, Polynomial.algEquivAevalXAddC_apply,
      Polynomial.aeval_X, map_add, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_neg] at h
    simpa only [sub_eq_add_neg] using h
  change reeQuotientFieldEmbedding n
    (originalReeOrbitSumCoordinateChange n
      (baseCoordinateTranslation n (-originalOrbitTameValue hn) RatFunc.X)) = _
  rw [originalReeOrbitSumFieldEmbedding_coordinateChange, ht, map_sub,
    originalReeOrbitSumFieldEmbedding_X, AlgHom.commutes]

private theorem normalizedStalkGenericMap {n : ℕ} (hn : 1 ≤ n)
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

theorem originalOrbitInfinityStalkLaurentEmbedding_reciprocal {n : ℕ} (hn : 1 ≤ n) :
    (originalOrbitInfinityStalkLaurentEmbedding hn (actualRationalInfinityStalkCoordinate n)).val =
      (originalBranchLaurentParameter hn)⁻¹ := by
  have h := normalizedStalkGenericMap hn (actualRationalInfinityStalkCoordinate n)
  rw [actualRationalInfinityStalkCoordinate_field, map_inv₀,
    map_inv₀, originalOrbitBranchNormalizedBaseHom_X] at h
  apply (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)).injective
  rw [originalOrbitInfinityStalkLaurentEmbedding_originalMap,
    reeFullQuotientGenericLaurentBaseEmbedding_commutes, map_inv₀,
    originalBranchLaurentParameter_originalMap]
  exact congrArg (fun z : embeddedField n => (z : LaurentTower.Extension n)) h

end Ree.RationalEquationField
