/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicScalarChartGeometry
import Ladic.ActualOpenSpecAlgebraBaseChangeChart
import Ladic.NativeSchemeIsoOpenImmersionRanges

/-! The unchanged original proper cubic after arbitrary coefficient
algebra base change has its two-open cover and affine, infinity and
Laurent tensor coordinate rings. All schemes and native section maps
come from the original fiber product. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
  (n : ℕ) (s : K) (hs : s ≠ 0)
  (B : Type) [CommRing B] [Algebra K B]

local instance : IsOpenImmersion (originalProperCubicAffineChartInclusion n s hs) := by
  letI : IsOpenImmersion (affineInclusion n s hs) := (chartInclusions_open n s hs).1
  unfold originalProperCubicAffineChartInclusion
  infer_instance

local instance : IsOpenImmersion (originalProperCubicInfinityChartInclusion n s hs) := by
  letI : IsOpenImmersion (infinityInclusion n s hs) := (chartInclusions_open n s hs).2
  unfold originalProperCubicInfinityChartInclusion
  infer_instance

local instance : IsOpenImmersion (originalProperCubicOverlapChartInclusion n s hs) := by
  unfold originalProperCubicOverlapChartInclusion
  infer_instance

def originalProperCubicAlgebraBaseChangeScheme : Scheme :=
  pullback (properCubicStructure n s hs)
    (Spec.map (CommRingCat.ofHom (algebraMap K B)))

def originalProperCubicAlgebraBaseChangeProjection :
    originalProperCubicAlgebraBaseChangeScheme n s hs B ⟶ properCubicScheme n s hs :=
  pullback.fst _ _

def originalProperCubicAlgebraAffineOpen :
    (originalProperCubicAlgebraBaseChangeScheme n s hs B).Opens :=
  originalProperCubicAlgebraBaseChangeProjection n s hs B ⁻¹ᵁ
    (originalProperCubicAffineChartInclusion n s hs).opensRange

def originalProperCubicAlgebraInfinityOpen :
    (originalProperCubicAlgebraBaseChangeScheme n s hs B).Opens :=
  originalProperCubicAlgebraBaseChangeProjection n s hs B ⁻¹ᵁ
    (originalProperCubicInfinityChartInclusion n s hs).opensRange

def originalProperCubicAlgebraOverlapOpen :
    (originalProperCubicAlgebraBaseChangeScheme n s hs B).Opens :=
  originalProperCubicAlgebraBaseChangeProjection n s hs B ⁻¹ᵁ
    (originalProperCubicOverlapChartInclusion n s hs).opensRange

theorem originalProperCubicAlgebraCharts_cover :
    originalProperCubicAlgebraAffineOpen n s hs B ⊔
      originalProperCubicAlgebraInfinityOpen n s hs B = ⊤ := by
  unfold originalProperCubicAlgebraAffineOpen originalProperCubicAlgebraInfinityOpen
  rw [← Scheme.Hom.preimage_sup, originalProperCubicScalarCharts_cover,
    Scheme.Hom.preimage_top]

theorem originalProperCubicAlgebraOverlap_eq_inf :
    originalProperCubicAlgebraOverlapOpen n s hs B =
      originalProperCubicAlgebraAffineOpen n s hs B ⊓
        originalProperCubicAlgebraInfinityOpen n s hs B := by
  let E := eqToIso (properCubicScheme_eq n s hs)
  letI : IsOpenImmersion (affineInclusion n s hs) := (chartInclusions_open n s hs).1
  letI : IsOpenImmersion (infinityInclusion n s hs) := (chartInclusions_open n s hs).2
  have ha : (originalProperCubicAffineChartInclusion n s hs).opensRange =
      E.hom ⁻¹ᵁ coherentAffineOpen n s hs :=
    nativeSchemeIsoOpenImmersionRange_of_eq E (affineInclusion n s hs)
      (originalProperCubicAffineChartInclusion n s hs) rfl
  have hi : (originalProperCubicInfinityChartInclusion n s hs).opensRange =
      E.hom ⁻¹ᵁ coherentInfinityOpen n s hs :=
    nativeSchemeIsoOpenImmersionRange_of_eq E (infinityInclusion n s hs)
      (originalProperCubicInfinityChartInclusion n s hs) rfl
  have ho : (originalProperCubicOverlapChartInclusion n s hs).opensRange =
      E.hom ⁻¹ᵁ coherentOverlapOpen n s hs :=
    nativeSchemeIsoOpenImmersionRange_of_eq E (toAffine n s ≫ affineInclusion n s hs)
      (originalProperCubicOverlapChartInclusion n s hs)
      (by exact (Category.assoc (toAffine n s) (affineInclusion n s hs) E.inv).symm)
  have h : (originalProperCubicOverlapChartInclusion n s hs).opensRange =
      (originalProperCubicAffineChartInclusion n s hs).opensRange ⊓
        (originalProperCubicInfinityChartInclusion n s hs).opensRange := by
    rw [ho, ha, hi, coherentOverlapOpen_eq_inf, Scheme.Hom.preimage_inf]
  unfold originalProperCubicAlgebraOverlapOpen originalProperCubicAlgebraAffineOpen
    originalProperCubicAlgebraInfinityOpen
  rw [h, Scheme.Hom.preimage_inf]

def originalProperCubicAlgebraAffineChartIso :
    (originalProperCubicAlgebraAffineOpen n s hs B).toScheme ≅
      Spec (CommRingCat.of (B ⊗[K] QuadraticLocalCurveAlgebra n s)) :=
  actualOpenSpecAlgebraBaseChangeChartIso K B (QuadraticLocalCurveAlgebra n s)
    (properCubicStructure n s hs) (originalProperCubicAffineChartInclusion n s hs)
    (originalProperCubicAffineChart_scalar n s hs)

def originalProperCubicAlgebraInfinityChartIso :
    (originalProperCubicAlgebraInfinityOpen n s hs B).toScheme ≅
      Spec (CommRingCat.of (B ⊗[K] CoordinateAlgebra n s)) :=
  actualOpenSpecAlgebraBaseChangeChartIso K B (CoordinateAlgebra n s)
    (properCubicStructure n s hs) (originalProperCubicInfinityChartInclusion n s hs)
    (originalProperCubicInfinityChart_scalar n s hs)

def originalProperCubicAlgebraOverlapChartIso :
    (originalProperCubicAlgebraOverlapOpen n s hs B).toScheme ≅
      Spec (CommRingCat.of (B ⊗[K] OverlapAlgebra n s)) :=
  actualOpenSpecAlgebraBaseChangeChartIso K B (OverlapAlgebra n s)
    (properCubicStructure n s hs) (originalProperCubicOverlapChartInclusion n s hs)
    (originalProperCubicOverlapChart_scalar n s hs)

def originalProperCubicAlgebraAffineSectionsIso :
    Γ(originalProperCubicAlgebraBaseChangeScheme n s hs B,
      originalProperCubicAlgebraAffineOpen n s hs B) ≅
        CommRingCat.of (B ⊗[K] QuadraticLocalCurveAlgebra n s) :=
  (originalProperCubicAlgebraAffineOpen n s hs B).topIso.symm ≪≫
    (Scheme.Γ.mapIso (originalProperCubicAlgebraAffineChartIso n s hs B).op).symm ≪≫
      Scheme.ΓSpecIso _

def originalProperCubicAlgebraInfinitySectionsIso :
    Γ(originalProperCubicAlgebraBaseChangeScheme n s hs B,
      originalProperCubicAlgebraInfinityOpen n s hs B) ≅
        CommRingCat.of (B ⊗[K] CoordinateAlgebra n s) :=
  (originalProperCubicAlgebraInfinityOpen n s hs B).topIso.symm ≪≫
    (Scheme.Γ.mapIso (originalProperCubicAlgebraInfinityChartIso n s hs B).op).symm ≪≫
      Scheme.ΓSpecIso _

def originalProperCubicAlgebraOverlapSectionsIso :
    Γ(originalProperCubicAlgebraBaseChangeScheme n s hs B,
      originalProperCubicAlgebraOverlapOpen n s hs B) ≅
        CommRingCat.of (B ⊗[K] OverlapAlgebra n s) :=
  (originalProperCubicAlgebraOverlapOpen n s hs B).topIso.symm ≪≫
    (Scheme.Γ.mapIso (originalProperCubicAlgebraOverlapChartIso n s hs B).op).symm ≪≫
      Scheme.ΓSpecIso _

end Ree.InfinityChart
