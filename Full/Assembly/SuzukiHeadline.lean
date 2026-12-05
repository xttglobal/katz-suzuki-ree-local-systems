/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiEndpoint.Endpoint
import Full.SuzukiChartImage.FromProperModel
import Full.Groups.BorelDegreeBoundProof

/-! # The Suzuki half of Theorem 1, assembled (intermediate endpoint)

Starting from the version-1 endpoint `katzSuzukiAffineImageFromProperSupport`:

* the paper's comparison `SmoothNearbyCyclesComparison` (field `nearby`) is gone: the endpoint
  `katzSuzukiAffineImageFromNormalChartImage` consumes the simultaneous chart restriction
  `SuzukiNormalChartImage` on the smooth completion instead, plus the standard corollary
  `ProperNormalizationFiniteHOneSurjective`;
* that chart restriction is derived from Stacks Tag 0A5G (`ProperHenselianFiniteHOne`), Gabber
  (`AffineHenselianFiniteHOne`) and one geometric input, `SuzukiNormalProperChartModel` below:
  a proper model, compatible with the charts, of the smooth completion of each geometric outer
  fibre. That input is BLOCKED here; `suzukiMainTheorem` (`MainTheorem.lean`) does not need it;
* `BorelDegreeBound` is the theorem `borelDegreeBound_of_one_le`. -/

noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.WittAiry Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Suzuki.SuzukiEndpoint Suzuki.OuterFourier
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

/-- **BLOCKED** (paper-specific geometry). For every geometric outer fibre, the smooth
completion `Q` of the outer curve (Mathlib's relative normalization of a compactification
with one point at infinity) has a proper model over a Henselian local ring compatible with
the Suzuki charts: `Suzuki.ChartImage.SuzukiProperChartModelExists` at
`j₁ = (outerGeometricProperOpen n p j hOver).toNormalization`. -/
def SuzukiNormalProperChartModel (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
    (v : Valuation Ω NNReal) [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs})
    {P : Scheme.{0}} (p : P ⟶ Spec (.of (OuterChartField n)))
    (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)
    [IsProper p] [IsOpenImmersion j]
    [QuasiCompact (outerGeometricProperOpen n (Ω := Ω) p j hOver)]
    [QuasiSeparated (outerGeometricProperOpen n (Ω := Ω) p j hOver)],
    OuterOnePointAtInfinity n p j →
      Suzuki.ChartImage.SuzukiProperChartModelExists n hn v extendsValue dense ℓ
        (outerGeometricProperOpen n (Ω := Ω) p j hOver).toNormalization

/-- The chart restriction consumed by the Suzuki endpoint, from a proper model. -/
theorem suzukiNormalChartImage_of_properModel (ℓ : ℕ) [Fact ℓ.Prime]
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (gabber : AffineHenselianFiniteHOne ℓ) (model : SuzukiNormalProperChartModel ℓ) :
    SuzukiNormalChartImage ℓ := by
  intro n hn _ Ω _ _ _ _ v _ _ extendsValue dense P p j hOver _ _ _ _ hone
  exact Suzuki.ChartImage.suzukiAlgebraicChartImage_of_properModel n hn v extendsValue dense ℓ _
    properBaseChange gabber (model n hn v extendsValue dense p j hOver hone)

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
  (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
local notation "K₀" => GeometricConstants

/-- Theorem 1, Suzuki, intermediate form (superseded by `suzukiMainTheorem`). The geometric image
of Katz's original affine Fourier sheaf is the Suzuki group, from the standard inputs listed and
the BLOCKED geometric input `model`. -/
theorem katzSuzukiAffineImageAssembled (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (model : SuzukiNormalProperChartModel ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (automorphisms : ChartInertia.IsometricAutomorphismExtension)
    (properSupport : Katz.CoverCharacter.ProperSupportFibreTheorem (fourthCoefficientField ℓ) ℓ)
    (wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ))
    (integralBetti : ProperCurveIntegralBetti ℓ)
    (normalization : ProperNormalizationFiniteHOneSurjective ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (properFinite : ProperFiniteHOne ℓ)
    (valued : CompleteValuationTheory)
    (ramification : LaurentKummerRamification)
    (exceptional : ExceptionalCharacters n (AlgebraicClosure (fourthCoefficientField ℓ)))
    (rank : WittAiryRank) (swan : WittAirySwan) (rigidity : WittAiryPhysicalRigidity)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (normal : NormalOpenFundamentalSurjectivity) (inertia : AffineBoundaryInertiaGeneration) :
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) :=
  katzSuzukiAffineImageFromNormalChartImage n C K ℓ std hn hℓ
    { automorphisms := automorphisms
      properSupport := properSupport
      wittRank := wittRank
      integralBetti := integralBetti
      chartImage := suzukiNormalChartImage_of_properModel ℓ properBaseChange gabber model
      normalization := normalization
      torsors := torsors
      gabber := gabber
      properFinite := properFinite }
    valued ramification (borelDegreeBound_of_one_le hn _) exceptional rank swan rigidity
    subgroup invariance normal inertia

end Suzuki.GrossMonodromy

#print axioms Suzuki.GrossMonodromy.suzukiNormalChartImage_of_properModel
#print axioms Suzuki.GrossMonodromy.katzSuzukiAffineImageAssembled
