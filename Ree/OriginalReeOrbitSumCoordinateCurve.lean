/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalReeOrbitSumQuotientGeneration
import Ree.ActualRationalBaseAutomorphisms
import Ree.MarkedNormalizationLocalCharts
import Ree.FullActualDifferentialBranch
import Ladic.ValuationChartPoleExclusion

/-! Realize the generated orbit-sum coordinate on the same proper
quotient. Its original marked pole is sent to infinity; every other
branch therefore has a finite value. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option autoImplicit false

def originalReeOrbitSumCoordinateChange (n : ℕ) :
    Base n ≃ₐ[LaurentTower.Constants n] Base n :=
  (originalReeOrbitSumRationalEquiv n).trans (reeInvariantRationalEquiv n).symm

def originalReeOrbitSumCoordinateCurve (n : ℕ) : gluedBaseScheme n ≅ gluedBaseScheme n :=
  baseRationalAutomorphism n (originalReeOrbitSumCoordinateChange n)

def originalReeOrbitSumFieldEmbedding (n : ℕ) : Base n →ₐ[LaurentTower.Constants n] embeddedField n :=
  (reeInvariantField n).val.comp (originalReeOrbitSumRationalEquiv n).toAlgHom

theorem originalReeOrbitSumFieldEmbedding_X (n : ℕ) :
    originalReeOrbitSumFieldEmbedding n RatFunc.X = originalReeOrbitSum n :=
  originalReeOrbitSumRationalEquiv_X n

theorem originalReeOrbitSumFieldEmbedding_coordinateChange (n : ℕ) (z : Base n) :
    reeQuotientFieldEmbedding n (originalReeOrbitSumCoordinateChange n z) =
      originalReeOrbitSumFieldEmbedding n z := by
  change ((reeInvariantRationalEquiv n)
    ((reeInvariantRationalEquiv n).symm ((originalReeOrbitSumRationalEquiv n) z)) :
      embeddedField n) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem originalReeOrbitSumCoordinateCurve_generic (n : ℕ) :
    equationGenericPoint n ≫ (reeQuotientCurve n ≫
      (originalReeOrbitSumCoordinateCurve n).hom) =
    Spec.map (CommRingCat.ofHom (originalReeOrbitSumFieldEmbedding n).toRingHom) ≫
      baseGenericPoint n := by
  rw [← Category.assoc, reeQuotientCurve_generic]
  have hg : reeQuotientGenericMap n =
      Spec.map (CommRingCat.ofHom (reeQuotientFieldEmbedding n).toRingHom) ≫
        baseGenericPoint n := by
    rw [baseGenericPoint_chart, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hE : baseGenericPoint n ≫ (originalReeOrbitSumCoordinateCurve n).hom =
      Spec.map (CommRingCat.ofHom (originalReeOrbitSumCoordinateChange n).toRingHom) ≫
        baseGenericPoint n := baseRationalAutomorphism_generic n (originalReeOrbitSumCoordinateChange n)
  change reeQuotientGenericMap n ≫ (originalReeOrbitSumCoordinateCurve n).hom = _
  rw [hg, Category.assoc, hE, ← Category.assoc,
    ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact originalReeOrbitSumFieldEmbedding_coordinateChange n

theorem originalReeOrbitSumCoordinateCurve_wild (n : ℕ) :
    (originalReeOrbitSumCoordinateCurve n).hom (reeQuotientCurve n (markedPoint n)) =
      baseInfinityPoint n := by
  letI : IsOpenImmersion (X := Spec (.of (PolynomialBase n))) (affineBaseToGlued n) :=
    affineBaseToGlued_open n
  let E := originalReeOrbitSumCoordinateCurve n
  let f : localScheme n ⟶ gluedBaseScheme n := localToGlued n ≫ reeQuotientCurve n ≫ E.hom
  have hnon : E.hom (reeQuotientCurve n (markedPoint n)) ≠
      genericPoint (gluedBaseScheme n) := by
    intro he
    apply reeFullDifferentialBranchLocus_nonGeneric n _ (reeFull_marked_mem_differential_branch n)
    exact E.hom.isOpenEmbedding.injective
      (he.trans (genericPoint_eq_of_isOpenImmersion E.hom).symm)
  obtain (⟨c, hc⟩ | hi) := baseNonGeneric_actualPoint_cover n _ hnon
  · have hx : f (IsLocalRing.closedPoint (valuationRing n)) ∈
        Set.range (affineBaseToGlued n) := by
      refine ⟨⟨Ladic.polynomialPointIdeal c, inferInstance⟩, ?_⟩
      change baseFinitePoint n c = E.hom (reeQuotientCurve n
        (localToGlued n (IsLocalRing.closedPoint (valuationRing n))))
      rw [markedLocalToGlued_closedPoint]
      exact hc
    let φ : PolynomialBase n →+* embeddedField n :=
      (originalReeOrbitSumFieldEmbedding n).toRingHom.comp
        (algebraMap (PolynomialBase n) (Base n))
    have hg : Spec.map (CommRingCat.ofHom (valuationRing n).subtype) ≫ f =
        Spec.map (CommRingCat.ofHom φ) ≫ affineBaseToGlued n := by
      change genericPointMap n ≫ (localToGlued n ≫
        (reeQuotientCurve n ≫ E.hom)) = _
      rw [← Category.assoc, localToGlued_generic,
        originalReeOrbitSumCoordinateCurve_generic, baseGenericPoint_chart,
        ← Category.assoc, ← Spec.map_comp]
      rfl
    have hv := Ladic.valuationChart_coordinate_le_one (valuation n)
      (affineBaseToGlued n) f φ hg hx (X : PolynomialBase n)
    have hxval : φ X = originalReeOrbitSum n := by
      change originalReeOrbitSumFieldEmbedding n
        (algebraMap (PolynomialBase n) (Base n) X) = _
      rw [RatFunc.algebraMap_X, originalReeOrbitSumFieldEmbedding_X]
    rw [hxval, originalReeOrbitSum_value] at hv
    have hgt := originalTameOrbitTerm_value_gt_one n
    change 1 < valuation n (pole n ^ (q n - 1)) at hgt
    rw [map_pow] at hgt
    exact False.elim (not_le_of_gt hgt hv)
  · exact hi

end Ree.RationalEquationField
