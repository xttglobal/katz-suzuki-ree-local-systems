/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiModel

/-! # The own-disc chart `Spec B_z → 𝒞_z`

`ownChi z` (a chosen lift, `ownChi_spec`), `ownChart z = Spec ownChi ≫ asCoverAffineChart`,
and `ownChart_generic`. Used by `SuzukiCharts.lean` (`suzukiChart z z = ownChart z`).

-/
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

/-- The bounded chart ring `B_j`. -/
abbrev chartB (j : (SuzukiField n)ˣ) :=
  boundedConstantPullback w (outerGeometricConstants n)
    (outerGeometricSmoothCharts n w extendsValue hn (selectedOuterChartEquiv n hn) dense).constantsUnit
    (OuterSpecialAlgebra n j)

/-- The own-disc chart ring map (a chosen lift). -/
def ownChi (z : (SuzukiField n)ˣ) :
    compAffineRing n hn w extendsValue z →+* chartB n hn w extendsValue dense z :=
  Classical.choose (suzukiOwnChartLift_exists n hn w extendsValue z dense)

theorem ownChi_spec (z : (SuzukiField n)ˣ) :
    (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense z).generic.comp
        (ownChi n hn w extendsValue dense z) =
      (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense z).restrict.comp
        (suzukiAffineMap n hn w extendsValue z) :=
  Classical.choose_spec (suzukiOwnChartLift_exists n hn w extendsValue z dense)

/-- The own-disc chart `Spec B_z → 𝒞_z`. -/
def ownChart (z : (SuzukiField n)ˣ) :
    Spec (CommRingCat.of (chartB n hn w extendsValue dense z)) ⟶ suzukiComponent n hn w extendsValue z :=
  Spec.map (CommRingCat.ofHom (ownChi n hn w extendsValue dense z)) ≫
    asCoverAffineChart w.valuationSubring 2 (compM₀ n hn w extendsValue z) (compF₀ n hn w extendsValue z)
      (compF₀_degree n hn w extendsValue z) (compM₁ n hn w extendsValue z)
      (compG n hn w extendsValue z) (compG' n hn w extendsValue z) (comp_compat n hn w extendsValue z)

theorem spec_ofHom_comp' {R S U : Type} [CommRing R] [CommRing S] [CommRing U] (f : R →+* S)
    (g : S →+* U) :
    Spec.map (CommRingCat.ofHom (g.comp f)) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

theorem ownChart_generic (z : (SuzukiField n)ˣ) :
    Spec.map (CommRingCat.ofHom (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense z).generic) ≫
        ownChart n hn w extendsValue dense z =
      Spec.map (CommRingCat.ofHom (Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense z).restrict) ≫
        suzukiGenericAffine n hn w extendsValue z := by
  rw [ownChart, ← Category.assoc, ← spec_ofHom_comp', ownChi_spec, spec_ofHom_comp', Category.assoc,
    suzukiGenericAffine]

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.ownChart_generic
