/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiEndpoint.OnePointStalk
import SuzukiKatzAffineProperSupportEndpoint

/-! # Original Suzuki affine monodromy without the nearby-cycles comparison

`katzSuzukiAffineImageFromChartImage` has exactly the conclusion of
`Suzuki.GrossMonodromy.katzSuzukiAffineImageFromProperSupport`. Its inputs are
those of that theorem with `SmoothNearbyCyclesComparison` (field `nearby` of
`ProperSupportFourierInputs`) replaced by

* `SuzukiOnePointChartImage ℓ` — the Suzuki chart image
  (`Suzuki.ChartImage.SuzukiAlgebraicChartImage`) for one-point compactifications;
* `FiniteHOneTorsorRepresentation ℓ` — Stacks Project, Tags 03AG/03RV
  (H¹ with finite constant coefficients classifies torsors) with the
  étale/pro-étale comparison, Stacks §61.19;
* `AffineHenselianFiniteHOne ℓ` — Gabber's affine analogue of proper base
  change, Stacks Project Tag 09ZI, with Tag 099W;
* `ProperFiniteHOne ℓ` — finiteness of H¹ of proper schemes over an
  algebraically closed field with finite coefficients, Stacks Project
  Tag 0GL0 with Tag 099W.

`katzSuzukiAffineImageFromNormalChartImage` takes the chart image on the
smooth completion (`SuzukiNormalChartImage`, the relative normalization of the
compactification in the affine curve) instead, plus the surjectivity
`ProperNormalizationFiniteHOneSurjective` (`OnePointStalk.lean`; standard, not formalised:
S7 in `HYPOTHESES.md`).

The proof copies the four version-1 declarations (`stalkFactorsOnProjectiveClosure`,
`projectiveChartKernel`, `katzSuzukiAffineImageFromProjectiveSources`,
`katzSuzukiAffineImageFromProperSupport`) with `nearby` replaced. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.WittAiry Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "K₀" => GeometricConstants

section Kernel

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (κ : GeometricConstantsˣ) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
  [Fintype (SuzukiField n)ˣ]

/-- `projectiveChartKernel` without the nearby-cycles comparison and without
`IsometricAutomorphismExtension`. -/
theorem onePointChartKernel (std : CompleteValuationTheory) (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (transport : InertiaPoint.GeometricPointTransport)
    (cover : Katz.CoverCharacter.FiniteCoverCompactBaseChange ℓ (fourthCoefficientField ℓ))
    (ambient : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ)) (betti : ProperCurveIntegralBetti ℓ)
    (image : OuterFourier.SuzukiOnePointChartImage ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ)
    (desc : closedDescendedAction n C κ ℓ)
    (rank : Module.finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n)
    [irred : (closureStalkRepresentation n C κ ℓ transport).IsIrreducible] :
    (chartBorelOverGross n κ C.Ω C.value (closure_chart_embedding n C κ)).ker ≤
      ((closedNormalizedAction n C κ ℓ desc).action.comp (closureInertiaMap n C)).ker := by
  letI := scaledChartBaseAlgebra n κ C.Ω
  let a : OuterChartField n →ₐ[InertiaPoint.Base n] C.Ω := closure_chart_embedding n C κ
  have chosen :
      @presentedChartEmbedding n C.Ω _ _ κ (scaledChartBaseAlgebra n κ C.Ω)
        (closureChartAlgebra n C κ) (closureChartTower n C κ) rfl = a := by
    exact AlgHom.ext (fun _ => rfl)
  change (chartBorelOverGross n κ C.Ω C.value a).ker ≤ _
  rw [← chosen]
  apply @descendedGrossMonodromy_kernel n C.Ω _ _ _ _ κ C.value ℓ _
    (scaledChartBaseAlgebra n κ C.Ω) (closureChartAlgebra n C κ) (constantsInChartField n)
    (constantsInChartField_scalarTower n) (closureChartTower n C κ) rfl
    (closedNormalizedAction n C κ ℓ desc) transport
  exact @OuterFourier.stalkFactorsOnOnePointClosure n hn _ GeometricConstants C.Ω _ _ _ _ _
    (constantsInMarkedBase n) (constantsInChartField n) (closureChartAlgebra n C κ)
    (constantsInChartField_scalarTower n) (scaledChartBaseAlgebra n κ C.Ω) (closureChartTower n C κ)
    C.value _ _ (closure_extends_chart n C κ std a) (closure_dense_chart n C κ a) ℓ _ _ hℓ
    transport rank irred cover ambient betti image torsors gabber finite

end Kernel

/-- Inputs for the local geometric calculation, with the nearby-cycles
comparison replaced by the Suzuki chart image and standard finite-coefficient
results. -/
structure ChartImageFourierInputs (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  automorphisms : ChartInertia.IsometricAutomorphismExtension
  properSupport : Katz.CoverCharacter.ProperSupportFibreTheorem (fourthCoefficientField ℓ) ℓ
  wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ)
  integralBetti : ProperCurveIntegralBetti ℓ
  chartImage : OuterFourier.SuzukiOnePointChartImage ℓ
  torsors : FiniteHOneTorsorRepresentation ℓ
  gabber : AffineHenselianFiniteHOne ℓ
  properFinite : ProperFiniteHOne ℓ

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
  (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
local notation "T" => fourthCoefficientField ℓ
local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)

/-- **Original Suzuki affine monodromy from the chart image.** Same
conclusion as `katzSuzukiAffineImageFromProperSupport`. -/
theorem katzSuzukiAffineImageFromChartImage (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (inputs : ChartImageFourierInputs ℓ)
    (valued : CompleteValuationTheory)
    (ramification : LaurentKummerRamification) (table : BorelDegreeBound n Ebar)
    (exceptional : ExceptionalCharacters n Ebar)
    (rank : WittAiryRank) (swan : WittAirySwan) (rigidity : WittAiryPhysicalRigidity)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (normal : NormalOpenFundamentalSurjectivity) (inertia : AffineBoundaryInertiaGeneration) :
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  exact affineImageFromEtaleChart n C K ℓ std (PointCoherence.pointPullbackCoherence T) hn hℓ
    PointCoherence.geometricPointTransport inputs.automorphisms valued
    (fun κ desc r irred => @onePointChartKernel n C κ ℓ _ _ _ valued hn hℓ
      PointCoherence.geometricPointTransport
      (Katz.CoverCharacter.finiteCoverCompactBaseChange T ℓ inputs.properSupport)
      inputs.wittRank inputs.integralBetti inputs.chartImage inputs.torsors inputs.gabber
      inputs.properFinite desc r irred)
    ramification table exceptional rank swan rigidity subgroup invariance normal inertia

/-- Inputs as `ChartImageFourierInputs`, with the chart image taken on the
smooth completion (relative normalization). -/
structure NormalChartImageFourierInputs (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  automorphisms : ChartInertia.IsometricAutomorphismExtension
  properSupport : Katz.CoverCharacter.ProperSupportFibreTheorem (fourthCoefficientField ℓ) ℓ
  wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ)
  integralBetti : ProperCurveIntegralBetti ℓ
  chartImage : OuterFourier.SuzukiNormalChartImage ℓ
  normalization : OuterFourier.ProperNormalizationFiniteHOneSurjective ℓ
  torsors : FiniteHOneTorsorRepresentation ℓ
  gabber : AffineHenselianFiniteHOne ℓ
  properFinite : ProperFiniteHOne ℓ

/-- **Original Suzuki affine monodromy from the chart image on the smooth
completion.** Same conclusion as `katzSuzukiAffineImageFromProperSupport`. -/
theorem katzSuzukiAffineImageFromNormalChartImage (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (inputs : NormalChartImageFourierInputs ℓ)
    (valued : CompleteValuationTheory)
    (ramification : LaurentKummerRamification) (table : BorelDegreeBound n Ebar)
    (exceptional : ExceptionalCharacters n Ebar)
    (rank : WittAiryRank) (swan : WittAirySwan) (rigidity : WittAiryPhysicalRigidity)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (normal : NormalOpenFundamentalSurjectivity) (inertia : AffineBoundaryInertiaGeneration) :
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) :=
  katzSuzukiAffineImageFromChartImage n C K ℓ std hn hℓ
    { automorphisms := inputs.automorphisms
      properSupport := inputs.properSupport
      wittRank := inputs.wittRank
      integralBetti := inputs.integralBetti
      chartImage := OuterFourier.onePointChartImage_of_normal inputs.chartImage inputs.normalization
      torsors := inputs.torsors
      gabber := inputs.gabber
      properFinite := inputs.properFinite }
    valued ramification table exceptional rank swan rigidity subgroup invariance normal inertia

end Suzuki.GrossMonodromy

#print axioms Suzuki.GrossMonodromy.katzSuzukiAffineImageFromChartImage
#print axioms Suzuki.GrossMonodromy.katzSuzukiAffineImageFromNormalChartImage
