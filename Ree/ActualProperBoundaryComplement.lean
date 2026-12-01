/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ActualProperInfinityBoundarySupport
import Ladic.TwoChartBoundaryComplement

/-! The two constructed reflection-fixed boundary schemes have precisely
the support outside the common multiplicative chart of the original proper
curve. The reduced origin is used only for support; the nonreduced
infinity fiber is not identified with it as a scheme. -/

noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem properAffineZero_range_eq_zeroLocus (n : ℕ) (s : K) :
    Set.range (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mkₐ K (properAffineZeroIdeal n s)).toRingHom)) =
      PrimeSpectrum.zeroLocus {quadraticLocalCurveX n s} := by
  change Set.range (PrimeSpectrum.comap
      (Ideal.Quotient.mkₐ K (properAffineZeroIdeal n s)).toRingHom) = _
  rw [_root_.range_comap_of_surjective _ _ (Ideal.Quotient.mkₐ_surjective K _)]
  have hk : RingHom.ker (Ideal.Quotient.mkₐ K (properAffineZeroIdeal n s)).toRingHom =
      properAffineZeroIdeal n s := Ideal.Quotient.mkₐ_ker K _
  rw [hk, properAffineZeroIdeal, PrimeSpectrum.zeroLocus_span]

theorem properAffineZero_range_eq_overlap_compl (n : ℕ) (s : K) :
    Set.range (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mkₐ K (properAffineZeroIdeal n s)).toRingHom)) =
      (Set.range (toAffine n s))ᶜ := by
  rw [properAffineZero_range_eq_zeroLocus]
  letI := (affineOverlapMap n s).toAlgebra
  letI : IsLocalization.Away (quadraticLocalCurveX n s) (OverlapAlgebra n s) := by
    change IsLocalization.Away
      (algebraMap (Polynomial K) (QuadraticLocalCurveAlgebra n s) Polynomial.X)
      (OverlapAlgebra n s)
    exact affineOverlapMap_localization n s
  have hr : Set.range (toAffine n s) =
      (PrimeSpectrum.basicOpen (quadraticLocalCurveX n s)).carrier := by
    change Set.range (PrimeSpectrum.comap (affineOverlapMap n s)) = _
    exact PrimeSpectrum.localization_away_comap_range (OverlapAlgebra n s)
      (quadraticLocalCurveX n s)
  rw [hr]
  ext x
  change (x ∈ PrimeSpectrum.zeroLocus {quadraticLocalCurveX n s}) ↔
    x ∉ PrimeSpectrum.basicOpen (quadraticLocalCurveX n s)
  simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
    PrimeSpectrum.mem_basicOpen, not_not]
  exact Iff.rfl

theorem properInfinityOrigin_range_eq_overlap_compl
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    Set.range (Spec.map (CommRingCat.ofHom (infinityOrigin n s).toRingHom)) =
      (Set.range (toInfinity n s hs))ᶜ := by
  change Set.range (PrimeSpectrum.comap (infinityOrigin n s).toRingHom) = _
  rw [infinityOrigin_range_eq_zeroLocus]
  letI := (infinityOverlapMap n s hs).toAlgebra
  letI : IsLocalization.Away (infinityU n s) (OverlapAlgebra n s) := by
    change IsLocalization.Away
      (algebraMap (Polynomial K) (CoordinateAlgebra n s) Polynomial.X)
      (OverlapAlgebra n s)
    exact infinityOverlapMap_localization n s hs
  have hr : Set.range (toInfinity n s hs) =
      (PrimeSpectrum.basicOpen (infinityU n s)).carrier := by
    change Set.range (PrimeSpectrum.comap (infinityOverlapMap n s hs)) = _
    exact PrimeSpectrum.localization_away_comap_range (OverlapAlgebra n s)
      (infinityU n s)
  rw [hr]
  ext x
  change (x ∈ PrimeSpectrum.zeroLocus {infinityU n s}) ↔
    x ∉ PrimeSpectrum.basicOpen (infinityU n s)
  simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
    PrimeSpectrum.mem_basicOpen, not_not]
  exact Iff.rfl

theorem properBoundary_range_eq_overlap_compl
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    Set.range (properAffineZeroInclusion n s hs) ∪
        Set.range (properInfinityOriginInclusion n s hs) =
      (Set.range (toAffine n s ≫ affineInclusion n s hs))ᶜ := by
  letI := (chartInclusions_open n s hs).1
  letI := (chartInclusions_open n s hs).2
  have h := twoChartBoundaryComplement
    (toAffine n s) (toInfinity n s hs)
    (affineInclusion n s hs) (infinityInclusion n s hs)
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ K
      (properAffineZeroIdeal n s)).toRingHom))
    (Spec.map (CommRingCat.ofHom (infinityOrigin n s).toRingHom))
    (affineInclusion n s hs).isOpenEmbedding.injective
    (infinityInclusion n s hs).isOpenEmbedding.injective
    (chartInclusions_cover n s hs)
    (fun o => congrArg (fun q : overlap n s ⟶ gluedCurve n s hs => q o)
      (chartInclusions_agree n s hs))
    (properAffineZero_range_eq_overlap_compl n s)
    (properInfinityOrigin_range_eq_overlap_compl n s hs)
  exact h

end Ree.InfinityChart
