/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyNative
import SuzukiActualLocalBorel

/-! Apply the checked outer-disc kernel to the lisse realization of the
descended sheaf on Gross's normalized torus. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
open Suzuki.FiniteCoverStalk
set_option autoImplicit false

local notation "kbar" => GeometricConstants
local notation "GrossBase" => LaurentSeries kbar
local notation "MarkedBase" => InertiaPoint.Base
local notation "M" => OuterChartField
attribute [local instance] constantsInMarkedBase

variable (n : ℕ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2] [Algebra GrossBase Ω]
  (κ : kbarˣ) (v : Valuation Ω NNReal) [v.IsNontrivial]
  [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : kbar)] [Fintype (SuzukiField n)ˣ]
  [aBase : Algebra (MarkedBase n) Ω] [aMΩ : Algebra (M n) Ω] [aKM : Algebra kbar (M n)]
  [towerConst : @IsScalarTower kbar (MarkedBase n) (M n) (constantsInMarkedBase n).toSMul
    (inferInstance : SMul (MarkedBase n) (M n)) aKM.toSMul]
  [towerExt : @IsScalarTower (MarkedBase n) (M n) Ω
    (inferInstance : SMul (MarkedBase n) (M n)) aMΩ.toSMul aBase.toSMul]
  (hBase : aBase = scaledChartBaseAlgebra n κ Ω)

local notation "E" => (fourthCoefficientField ℓ : Type)
local notation "V" => OuterFourier.V (k := kbar) (Ω := Ω) n ℓ
local notation "iInf" => chartInertiaToGeometric (k := kbar) grossInverseUnit
  (ChartInertia.preserving (B := GrossBase) v)
local notation "localAction" => @OuterFourier.stalkRepresentation n kbar Ω _ _ _ _
  (constantsInMarkedBase n) aKM towerConst aBase aMΩ towerExt v ℓ _

/-- The local kernel of the lisse monodromy follows from the outer-chart
calculation, expressed on the same geometric stalk. -/
theorem descendedGrossMonodromy_chartKernel
    (system : DescendedGrossMonodromy (Ω := Ω) n κ ℓ hBase)
    (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (extendsValue : ∀ x, v (algebraMap (M n) Ω x) = originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (M n) x.ofAbs})
    (transport : InertiaPoint.GeometricPointTransport)
    (rank : Module.finrank E V = D n)
    [irred : Representation.IsIrreducible (localAction transport)]
    (automorphisms : ChartInertia.IsometricAutomorphismExtension)
    (nagata : NagataCompactificationOverField)
    (baseChange : FiniteCoverBaseChange ℓ) (ambient : ReducedWittCompactRank ℓ E)
    (localize : OnePunctureLocalization ℓ E) (curveBetti : ArtinSchreierBetti ℓ E)
    (identities : CompactIdentity E)
    (nearby : Katz.GaussChartSpecialization.SmoothNearbyCyclesComparison) :
    (chartBorelOverGross n κ Ω v (presentedChartEmbedding n κ hBase)).ker ≤
      (system.action.comp iInf).ker := by
  apply descendedGrossMonodromy_kernel n κ v ℓ hBase system transport
  exact @OuterFourier.stalkRepresentation_factors n hn _ kbar Ω _ _ _ _ _
    (constantsInMarkedBase n) aKM aMΩ towerConst aBase towerExt v _ _
    extendsValue dense ℓ _ _ hℓ transport rank irred automorphisms nagata baseChange ambient
    localize curveBetti identities nearby

end Suzuki.GrossMonodromy
