/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiInfinityLift
import Full.ComponentModel.SuzukiOwnChart

/-! # The charts `Spec B_j → 𝒞_z` and their generic compatibility

`suzukiChart z j`: for `j = z` the own-disc chart through the affine chart of `𝒞_z`
(`suzukiOwnChartLift_exists`), for `j ≠ z` through the infinity chart
(`suzukiOtherChartLift_exists`).

* `suzukiChart_generic_affine`: `Spec T_j → Spec B_j → 𝒞_z` equals
  `Spec T_j → Spec A → 𝒞_z` (the generic affine map), for every `j`.
* `suzukiChart_generic`: the `ComponentGeometry.chart_generic` field, for any extension
  `g : Q ⟶ 𝒞_z` of the generic affine map along `j₁ : Spec A ⟶ Q`. -/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

/-- The other-disc chart ring map (a chosen lift), `j ≠ k`. -/
def otherChi {j k : (SuzukiField n)ˣ} (hne : j ≠ k) :
    coverBRing 2 (asInfinityCoordinate w.valuationSubring 2 (compM₀ n hn w extendsValue k)
        (compF₀ n hn w extendsValue k)) (compM₁ n hn w extendsValue k) (compG' n hn w extendsValue k) →+*
      chartB n hn w extendsValue dense j :=
  Classical.choose (suzukiOtherChartLift_exists n hn w extendsValue dense hne)

theorem otherChi_spec {j k : (SuzukiField n)ˣ} (hne : j ≠ k) :
    (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).generic.comp
        (otherChi n hn w extendsValue dense hne) =
      infinityToChart n hn w extendsValue dense hne :=
  Classical.choose_spec (suzukiOtherChartLift_exists n hn w extendsValue dense hne)

/-- The other-disc chart `Spec B_j → 𝒞_k`, `j ≠ k`. -/
def otherChart {j k : (SuzukiField n)ˣ} (hne : j ≠ k) :
    Spec (CommRingCat.of (chartB n hn w extendsValue dense j)) ⟶ suzukiComponent n hn w extendsValue k :=
  Spec.map (CommRingCat.ofHom (otherChi n hn w extendsValue dense hne)) ≫
    asCoverInfinityChart w.valuationSubring 2 (compM₀ n hn w extendsValue k) (compF₀ n hn w extendsValue k)
      (compF₀_degree n hn w extendsValue k) (compM₁ n hn w extendsValue k)
      (compG n hn w extendsValue k) (compG' n hn w extendsValue k) (comp_compat n hn w extendsValue k)

open Classical in
/-- **The chart `j` of the component model `𝒞_z`.** -/
def suzukiChart (z j : (SuzukiField n)ˣ) :
    Spec (CommRingCat.of (chartB n hn w extendsValue dense j)) ⟶ suzukiComponent n hn w extendsValue z :=
  if h : j = z then
    eqToHom (by rw [h]) ≫ ownChart n hn w extendsValue dense z
  else otherChart n hn w extendsValue dense h

/-- **Generic compatibility of every chart** with the generic affine map. -/
theorem suzukiChart_generic_affine (z j : (SuzukiField n)ˣ) :
    Spec.map (CommRingCat.ofHom (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).generic) ≫
        suzukiChart n hn w extendsValue dense z j =
      Spec.map (CommRingCat.ofHom (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).restrict) ≫
        suzukiGenericAffine n hn w extendsValue z := by
  by_cases h : j = z
  · subst h
    rw [suzukiChart, dif_pos rfl, eqToHom_refl, Category.id_comp]
    exact ownChart_generic n hn w extendsValue dense j
  · rw [suzukiChart, dif_neg h, otherChart]
    exact suzukiOtherChart_generic n hn w extendsValue dense h _ (otherChi_spec n hn w extendsValue dense h)

/-- **`chart_generic`** of `ComponentGeometry`, for any `g` extending the generic affine map
along `j₁` (e.g. from `outerNormalization_extend_of_isProper`). -/
theorem suzukiChart_generic {Q : Scheme.{0}}
    (j₁ : Spec (CommRingCat.of (OuterGeometricAlgebra n Ω)) ⟶ Q) (z : (SuzukiField n)ˣ)
    (g : Q ⟶ suzukiComponent n hn w extendsValue z)
    (hg : j₁ ≫ g = suzukiGenericAffine n hn w extendsValue z) (j : (SuzukiField n)ˣ) :
    Spec.map (CommRingCat.ofHom (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).generic) ≫
        suzukiChart n hn w extendsValue dense z j =
      Spec.map (CommRingCat.ofHom (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense j).restrict) ≫
        j₁ ≫ g := by
  rw [hg]; exact suzukiChart_generic_affine n hn w extendsValue dense z j

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.suzukiChart_generic
