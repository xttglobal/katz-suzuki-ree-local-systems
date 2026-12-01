/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicChartUnitNormSections
import Ladic.NativeSchemeOpenChartUnitNormPresheaf

/-! The same original proper cubic projection now has local norm natural
transformations on all rational-base subopens contained in either
original chart. Scheme structure maps and the determinant norms supply
them. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

def originalProperCubicAffineChartUnitNormRestriction :=
  nativeSchemeOpenChartUnitNormRestriction RationalBase.affine
    (originalProperCubicNormProjection n s hs) (quadraticLocalCurveProjection n s)
    (originalProperCubicAffineChartInclusion n s hs)
    (originalProperCubicAffineChart_norm_square n s hs) (originalCubicAffineUnitSheafNorm n s)

def originalProperCubicInfinityChartUnitNormRestriction :=
  nativeSchemeOpenChartUnitNormRestriction RationalBase.infinity
    (originalProperCubicNormProjection n s hs) (projection n s)
    (originalProperCubicInfinityChartInclusion n s hs)
    (originalProperCubicInfinityChart_norm_square n s hs) (originalCubicInfinityUnitSheafNorm n s)

end Ree.InfinityChart
