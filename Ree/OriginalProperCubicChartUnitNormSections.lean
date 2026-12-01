/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicNormProjection
import Ree.OriginalCubicNativeAffineUnitSheafNorm
import Ladic.NativeSchemeOpenChartUnitNormSections

/-! Local norms of unit sections on the same original proper cubic
source and same original proper rational base. The inputs are true
proper-source section units; chart restriction and target chart inverse
are scheme structure maps. The chart norms are independently constructed
determinants. Global gluing remains a separate step. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

def originalProperCubicAffineChartInclusion :
    quadraticLocalCurve n s ⟶ properCubicScheme n s hs :=
  affineInclusion n s hs ≫ (eqToIso (properCubicScheme_eq n s hs)).inv

def originalProperCubicInfinityChartInclusion :
    chart n s ⟶ properCubicScheme n s hs :=
  infinityInclusion n s hs ≫ (eqToIso (properCubicScheme_eq n s hs)).inv

theorem originalProperCubicAffineChart_norm_square :
    originalProperCubicAffineChartInclusion n s hs ≫ originalProperCubicNormProjection n s hs =
      quadraticLocalCurveProjection n s ≫ RationalBase.affine := by
  unfold originalProperCubicAffineChartInclusion originalProperCubicNormProjection
  rw [Category.assoc, ← Category.assoc (eqToIso (properCubicScheme_eq n s hs)).inv,
    Iso.inv_hom_id, Category.id_comp]
  exact affineInclusion_cubicMap n s hs

theorem originalProperCubicInfinityChart_norm_square :
    originalProperCubicInfinityChartInclusion n s hs ≫ originalProperCubicNormProjection n s hs =
      projection n s ≫ RationalBase.infinity := by
  unfold originalProperCubicInfinityChartInclusion originalProperCubicNormProjection
  rw [Category.assoc, ← Category.assoc (eqToIso (properCubicScheme_eq n s hs)).inv,
    Iso.inv_hom_id, Category.id_comp]
  exact infinityInclusion_cubicMap n s hs

def originalProperCubicAffineChartUnitNormSection
    (V : (RationalBase.base (K := K)).Opens) (hV : V ≤ RationalBase.affine.opensRange) :
    Additive (Γ(properCubicScheme n s hs, originalProperCubicNormProjection n s hs ⁻¹ᵁ V))ˣ →+
      Additive (Γ(RationalBase.base (K := K), V))ˣ :=
  nativeSchemeOpenChartUnitNormSection (originalProperCubicNormProjection n s hs)
    (quadraticLocalCurveProjection n s) (originalProperCubicAffineChartInclusion n s hs)
    RationalBase.affine (originalProperCubicAffineChart_norm_square n s hs)
    (originalCubicAffineUnitSheafNorm n s) V hV

def originalProperCubicInfinityChartUnitNormSection
    (V : (RationalBase.base (K := K)).Opens) (hV : V ≤ RationalBase.infinity.opensRange) :
    Additive (Γ(properCubicScheme n s hs, originalProperCubicNormProjection n s hs ⁻¹ᵁ V))ˣ →+
      Additive (Γ(RationalBase.base (K := K), V))ˣ :=
  nativeSchemeOpenChartUnitNormSection (originalProperCubicNormProjection n s hs)
    (projection n s) (originalProperCubicInfinityChartInclusion n s hs)
    RationalBase.infinity (originalProperCubicInfinityChart_norm_square n s hs)
    (originalCubicInfinityUnitSheafNorm n s) V hV

end Ree.InfinityChart
