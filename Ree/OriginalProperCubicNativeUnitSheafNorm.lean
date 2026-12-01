/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicChartUnitNormCompatibility
import Ladic.NativeBinaryOpenSheafHomGluing

/-! The same original globally finite-flat proper cubic projection now
has its unit-sheaf norm. It glues the chart determinant norms using
proved equality on every overlap subopen. The component and uniqueness
formulas retain both original chart maps. -/
noncomputable section
namespace Ree.InfinityChart
open AlgebraicGeometry CategoryTheory Opposite Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

def originalProperCubicNativeUnitSheafNorm :
    nativeSchemeUnitPushforward (originalProperCubicNormProjection n s hs) ⟶
      ringUnitsSheaf (RationalBase.base (K := K)).sheaf :=
  ⟨nativeBinaryOpenSheafHom_glue
    (nativeSchemeUnitPushforward (originalProperCubicNormProjection n s hs)).obj
    (ringUnitsSheaf (RationalBase.base (K := K)).sheaf)
    RationalBase.affine.opensRange RationalBase.infinity.opensRange
    (originalProperCubicAffineChartUnitNormRestriction n s hs)
    (originalProperCubicInfinityChartUnitNormRestriction n s hs)
    (originalProperCubicChartUnitNorm_compatible n s hs) originalRationalNormCharts_cover⟩

theorem originalProperCubicNativeUnitSheafNorm_affine
    (W : (RationalBase.base (K := K)).Opens) (hW : W ≤ RationalBase.affine.opensRange) :
    (originalProperCubicNativeUnitSheafNorm n s hs).hom.app (op W) =
      (originalProperCubicAffineChartUnitNormRestriction n s hs).app (op ⟨W, hW⟩) :=
  nativeBinaryOpenSheafHom_glue_left _ _ _ _ _ _ _ originalRationalNormCharts_cover W hW

theorem originalProperCubicNativeUnitSheafNorm_infinity
    (W : (RationalBase.base (K := K)).Opens) (hW : W ≤ RationalBase.infinity.opensRange) :
    (originalProperCubicNativeUnitSheafNorm n s hs).hom.app (op W) =
      (originalProperCubicInfinityChartUnitNormRestriction n s hs).app (op ⟨W, hW⟩) :=
  nativeBinaryOpenSheafHom_glue_right _ _ _ _ _ _ _ originalRationalNormCharts_cover W hW

theorem originalProperCubicNativeUnitSheafNorm_unique
    (N : nativeSchemeUnitPushforward (originalProperCubicNormProjection n s hs) ⟶
      ringUnitsSheaf (RationalBase.base (K := K)).sheaf)
    (hA : ∀ W (hW : W ≤ RationalBase.affine.opensRange),
      N.hom.app (op W) =
        (originalProperCubicAffineChartUnitNormRestriction n s hs).app (op ⟨W, hW⟩))
    (hB : ∀ W (hW : W ≤ RationalBase.infinity.opensRange),
      N.hom.app (op W) =
        (originalProperCubicInfinityChartUnitNormRestriction n s hs).app (op ⟨W, hW⟩)) :
    N = originalProperCubicNativeUnitSheafNorm n s hs := by
  apply Sheaf.hom_ext
  exact nativeBinaryOpenSheafHom_glue_unique _ _ _ _ _ _ _ originalRationalNormCharts_cover
    N.hom hA hB

end Ree.InfinityChart
