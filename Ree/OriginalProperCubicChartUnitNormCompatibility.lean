/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicNormOverlapGeometry
import Ree.OriginalCubicNativeOverlapUnitSheafNorm
import Ladic.NativeSchemeChartUnitNormRefinement

/-! The two original chart norms agree on every common ambient subopen.
Both are refined to the same original Laurent norm, using the already
proved whole sheaf norm squares and the source/target gluing identities. -/
noncomputable section
namespace Ree.InfinityChart
open AlgebraicGeometry CategoryTheory Opposite Ladic
open scoped LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem chartUnitNormRestriction_congr
    {X Y A B : Scheme} (p : X ⟶ Y) (q : A ⟶ B)
    (b c : A ⟶ X) (i j : B ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : b ≫ p = q ≫ i) (t : c ≫ p = q ≫ j)
    (N : nativeSchemeUnitPushforward q ⟶ ringUnitsSheaf B.sheaf)
    (hb : b = c) (hi : i = j) (W : Y.Opens)
    (hW : W ≤ i.opensRange) (hV : W ≤ j.opensRange) :
    (nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) =
      (nativeSchemeOpenChartUnitNormRestriction j p q c t N).app (op ⟨W, hV⟩) := by
  subst c
  subst j
  rfl

variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

theorem originalProperCubicChartUnitNorm_compatible
    (W : (RationalBase.base (K := K)).Opens)
    (hW : W ≤ RationalBase.affine.opensRange)
    (hV : W ≤ RationalBase.infinity.opensRange) :
    (originalProperCubicAffineChartUnitNormRestriction n s hs).app (op ⟨W, hW⟩) =
      (originalProperCubicInfinityChartUnitNormRestriction n s hs).app (op ⟨W, hV⟩) := by
  have hWK : W ≤ (RationalBase.negative (K := K) ≫ RationalBase.affine).opensRange := by
    rw [originalRationalNormOverlap_range]
    exact le_inf hW hV
  have hVL : W ≤ (RationalBase.positive (K := K) ≫ RationalBase.infinity).opensRange := by
    intro y hy
    have hyK := hWK hy
    change ∃ z, (RationalBase.negative ≫ RationalBase.affine) z = y at hyK
    change ∃ z, (RationalBase.positive ≫ RationalBase.infinity) z = y
    obtain ⟨z, hz⟩ := hyK
    exact ⟨z, (congrArg (fun f : Spec (CommRingCat.of K[T;T⁻¹]) ⟶ RationalBase.base => f z)
      originalRationalNormOverlap_target).symm.trans hz⟩
  let p := originalProperCubicNormProjection n s hs
  let r := actualFiniteFreeAffineProjection K[T;T⁻¹] (OverlapAlgebra n s)
  let b := originalProperCubicAffineChartInclusion n s hs
  let c := originalProperCubicInfinityChartInclusion n s hs
  let M := originalCubicOverlapUnitSheafNorm n s
  have hA : toAffine n s ≫ quadraticLocalCurveProjection n s = r ≫ RationalBase.negative :=
    actualSpecNormProjectionSquare oppositeCoordinate (affineOverlapMap n s)
      (affineOverlapMap_base n s)
  have hB : toInfinity n s hs ≫ projection n s = r ≫ RationalBase.positive :=
    actualSpecNormProjectionSquare laurentCoordinate (infinityOverlapMap n s hs)
      (infinityOverlapMap_base n s hs)
  have hAR := nativeSchemeChartRefinedSquare p (quadraticLocalCurveProjection n s) r
    b (toAffine n s) RationalBase.affine RationalBase.negative
    (originalProperCubicAffineChart_norm_square n s hs) hA
  have hBR := nativeSchemeChartRefinedSquare p (projection n s) r
    c (toInfinity n s hs) RationalBase.infinity RationalBase.positive
    (originalProperCubicInfinityChart_norm_square n s hs) hB
  calc
    (originalProperCubicAffineChartUnitNormRestriction n s hs).app (op ⟨W, hW⟩) =
        (nativeSchemeOpenChartUnitNormRestriction (RationalBase.negative ≫ RationalBase.affine)
          p r (toAffine n s ≫ b) hAR M).app (op ⟨W, hWK⟩) :=
      nativeSchemeOpenChartUnitNormRestriction_refinement p (quadraticLocalCurveProjection n s) r
        b (toAffine n s) RationalBase.affine RationalBase.negative
        (originalCubicAffineUnitSheafNorm n s) M
        (originalProperCubicAffineChart_norm_square n s hs) hA
        (originalCubicAffineUnitSheafNorm_overlap n s) W hW hWK
    _ = (nativeSchemeOpenChartUnitNormRestriction (RationalBase.positive ≫ RationalBase.infinity)
          p r (toInfinity n s hs ≫ c) hBR M).app (op ⟨W, hVL⟩) :=
      chartUnitNormRestriction_congr p r (toAffine n s ≫ b) (toInfinity n s hs ≫ c)
        (RationalBase.negative ≫ RationalBase.affine)
        (RationalBase.positive ≫ RationalBase.infinity) hAR hBR M
        (originalProperCubicNormOverlap_source n s hs) originalRationalNormOverlap_target W hWK hVL
    _ = (originalProperCubicInfinityChartUnitNormRestriction n s hs).app (op ⟨W, hV⟩) :=
      (nativeSchemeOpenChartUnitNormRestriction_refinement p (projection n s) r
        c (toInfinity n s hs) RationalBase.infinity RationalBase.positive
        (originalCubicInfinityUnitSheafNorm n s) M
        (originalProperCubicInfinityChart_norm_square n s hs) hB
        (originalCubicInfinityUnitSheafNorm_overlap n s hs) W hV hVL).symm

end Ree.InfinityChart
