/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiOwnChart
import Full.ComponentModel.SuzukiAssemblyNu

/-! # Statement: the own-disc reduction, with the deck automorphism

`SuzukiOwnReduce` (proved as `suzukiOwnReduce` in `SuzukiOwnReduce.lean`): for every component `z` there is
an automorphism `deck` of `quadraticGluedCurve n` fixing the point at infinity
`suzukiInfinityPt n`, such that the reduction of the own-disc chart `ownChart z`
(`= suzukiChart z z`) is the residue inclusion of `z` followed by
`deck ≫ suzukiNu0 z ≫ (suzukiClosedFibreIso' z).hom` and the closed-fibre inclusion.
Same binders as `Suzuki.ComponentModel.Assembly.SuzukiChartsReduce`. -/
noncomputable section
namespace Suzuki.ComponentModel.Assembly
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel Katz.FiniteCoefficients
  CategoryTheory CategoryTheory.Limits AlgebraicGeometry Suzuki.ComponentModel Suzuki.ChartImage
  Suzuki.OuterFourier
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-- The own-disc reduction at one `Ω`. -/
def SuzukiOwnReduceAt (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
    {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
    (v : Valuation Ω NNReal)
    (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs}) :
    Prop :=
  ∀ z : (SuzukiField n)ˣ,
    ∃ deck : quadraticGluedCurve (K := GeometricConstants) n ≅
        quadraticGluedCurve (K := GeometricConstants) n,
      suzukiInfinityPt n ≫ deck.hom = suzukiInfinityPt n ∧
      Spec.map (CommRingCat.ofHom (suzukiChartModels n hn v extendsValue dense z).reduce) ≫
          ownChart n hn v extendsValue dense z =
        (algebraicResidueInclusion (outerResidueOpen n) z ≫ suzukiContraction n z ≫
          deck.hom ≫ suzukiNu0 n hn v extendsValue dense z ≫
            (suzukiClosedFibreIso' n hn v extendsValue dense z).hom) ≫
          closedFibreInclusion (suzukiComponentStructure n hn v extendsValue z)

/-- **Own-disc reduction** (statement; proved as `suzukiOwnReduce` in `SuzukiOwnReduce.lean`). -/
def SuzukiOwnReduce : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
    (v : Valuation Ω NNReal) [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs}),
    SuzukiOwnReduceAt n hn v extendsValue dense

end Suzuki.ComponentModel.Assembly
