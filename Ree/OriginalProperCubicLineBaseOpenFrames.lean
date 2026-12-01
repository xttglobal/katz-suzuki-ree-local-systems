/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicChartUnitNormSections
import Ladic.NativeFiniteChartLineBaseOpenFrames

/-! Every line on the same original proper cubic has frame sheaf
sections on inverse images of base neighborhoods of every prime in both
original charts. The original Cartesian squares are transported by the
proper-scheme equality; finite algebra spreading constructs the frames. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic Polynomial Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

theorem originalProperCubicAffineChart_norm_cartesian :
    IsPullback (quadraticLocalCurveProjection n s)
      (originalProperCubicAffineChartInclusion n s hs)
      RationalBase.affine (originalProperCubicNormProjection n s hs) := by
  apply (cubicMap_affine_cartesian n s hs).flip.of_iso
    (Iso.refl _) (Iso.refl _) (eqToIso (properCubicScheme_eq n s hs)).symm (Iso.refl _)
  · simp
  · simp [originalProperCubicAffineChartInclusion]
  · simp
  · unfold originalProperCubicNormProjection
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.inv_hom_id_assoc]

theorem originalProperCubicInfinityChart_norm_cartesian :
    IsPullback (projection n s)
      (originalProperCubicInfinityChartInclusion n s hs)
      RationalBase.infinity (originalProperCubicNormProjection n s hs) := by
  apply (cubicMap_infinity_cartesian n s hs).flip.of_iso
    (Iso.refl _) (Iso.refl _) (eqToIso (properCubicScheme_eq n s hs)).symm (Iso.refl _)
  · simp
  · simp [originalProperCubicInfinityChartInclusion]
  · simp
  · unfold originalProperCubicNormProjection
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.inv_hom_id_assoc]

theorem originalProperCubicAffineLine_baseOpenFrameSection
    (L : NativeGeometricLine (properCubicScheme n s hs)) (x : PrimeSpectrum K[X]) :
    ∃ a ∉ x.asIdeal, Nonempty ((moduleLineFrameSheaf (properCubicScheme n s hs).sheaf L.val).obj.obj
      (op (originalProperCubicNormProjection n s hs ⁻¹ᵁ
        (RationalBase.affine ''ᵁ PrimeSpectrum.basicOpen a)))) := by
  letI : IsOpenImmersion (originalProperCubicAffineChartInclusion n s hs) := by
    letI : IsOpenImmersion (affineInclusion n s hs) := (chartInclusions_open n s hs).1
    unfold originalProperCubicAffineChartInclusion
    infer_instance
  exact nativeFiniteChartLine_baseOpenFrameSection (K[X]) (QuadraticLocalCurveAlgebra n s)
    (originalProperCubicNormProjection n s hs) RationalBase.affine
    (originalProperCubicAffineChartInclusion n s hs)
    (originalProperCubicAffineChart_norm_cartesian n s hs) L x.asIdeal

theorem originalProperCubicInfinityLine_baseOpenFrameSection
    (L : NativeGeometricLine (properCubicScheme n s hs)) (x : PrimeSpectrum K[X]) :
    ∃ a ∉ x.asIdeal, Nonempty ((moduleLineFrameSheaf (properCubicScheme n s hs).sheaf L.val).obj.obj
      (op (originalProperCubicNormProjection n s hs ⁻¹ᵁ
        (RationalBase.infinity ''ᵁ PrimeSpectrum.basicOpen a)))) := by
  letI : IsOpenImmersion (originalProperCubicInfinityChartInclusion n s hs) := by
    letI : IsOpenImmersion (infinityInclusion n s hs) := (chartInclusions_open n s hs).2
    unfold originalProperCubicInfinityChartInclusion
    infer_instance
  exact nativeFiniteChartLine_baseOpenFrameSection (K[X]) (CoordinateAlgebra n s)
    (originalProperCubicNormProjection n s hs) RationalBase.infinity
    (originalProperCubicInfinityChartInclusion n s hs)
    (originalProperCubicInfinityChart_norm_cartesian n s hs) L x.asIdeal

end Ree.InfinityChart
