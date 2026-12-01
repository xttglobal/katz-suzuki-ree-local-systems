/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicChartUnitNormRestrictions
import Ladic.BinaryOpenGluingIntersection

/-! The exact chart overlap used by the proper cubic norm is the
original Laurent gluing. Its original target range is precisely the
intersection, and both original source inclusions agree. -/
noncomputable section
namespace Ree.InfinityChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

theorem originalRationalNormOverlap_target :
    RationalBase.negative (K := K) ≫ RationalBase.affine =
      RationalBase.positive ≫ RationalBase.infinity :=
  pushout.condition

theorem originalRationalNormOverlap_range :
    (RationalBase.negative (K := K) ≫ RationalBase.affine).opensRange =
      RationalBase.affine.opensRange ⊓ RationalBase.infinity.opensRange := by
  ext z
  change (∃ w, (RationalBase.negative ≫ RationalBase.affine) w = z) ↔
    (∃ a, RationalBase.affine a = z) ∧ (∃ b, RationalBase.infinity b = z)
  exact binaryOpenGluing_overlap_range RationalBase.negative RationalBase.positive z

theorem originalRationalNormCharts_cover :
    (RationalBase.affine (K := K)).opensRange ⊔ RationalBase.infinity.opensRange = ⊤ := by
  ext z
  change ((∃ a, RationalBase.affine a = z) ∨ (∃ b, RationalBase.infinity b = z)) ↔ True
  exact ⟨fun _ => trivial, fun _ => RationalBase.covered z⟩

theorem originalProperCubicNormOverlap_source (n : ℕ) (s : K) (hs : s ≠ 0) :
    toAffine n s ≫ originalProperCubicAffineChartInclusion n s hs =
      toInfinity n s hs ≫ originalProperCubicInfinityChartInclusion n s hs := by
  unfold originalProperCubicAffineChartInclusion originalProperCubicInfinityChartInclusion
  rw [← Category.assoc, chartInclusions_agree, Category.assoc]

end Ree.InfinityChart
