/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiIntegration.EtaleKummerImage
import Full.Assembly.SuzukiHeadline
import Full.Fundamental.CompleteValuation

/-! # The Suzuki endpoint without `IsometricAutomorphismExtension` and `CompleteValuationTheory`

`katzSuzukiAffineImageFromNormalChartImage` (`Full/SuzukiEndpoint/Endpoint.lean`) used both inputs
only through
* `affineImageFromEtaleChart`, i.e. `closureCompleteFibreOrbits`, `closureNormalizedImage`,
  `closureGrossFilling_of_affineInertia`, `closureOriginalOnePunctureRigidity_of_source` and
  `closureOriginalInertiaIrreducible`, which reach them through `closureAlgebraicCore_lift`
  (four times) and `closure_henselian_subfield` / `closure_henselian_range`;
* `closure_extends_chart` in `onePointChartKernel`.

Every one of these is replaced by its `_free` copy in this directory (the original declaration
with the arguments removed and `closureAlgebraicCore_lift_free`,
`closure_henselian_subfield_free`, `closure_henselian_range_free`,
`closure_extends_chart_reduced` substituted). `BorelDegreeBound` is
`borelDegreeBound_of_one_le`. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.WittAiry Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Suzuki.SuzukiEndpoint Suzuki.OuterFourier
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
local notation "K₀" => GeometricConstants

section Kernel

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (κ : GeometricConstantsˣ) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
  [Fintype (SuzukiField n)ˣ]

/-- `onePointChartKernel` without `CompleteValuationTheory`. -/
theorem onePointChartKernel_free (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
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
    C.value _ _ (closure_extends_chart_reduced n C κ a) (closure_dense_chart n C κ a) ℓ _ _ hℓ
    transport rank irred cover ambient betti image torsors gabber finite

end Kernel

/-- `ChartImageFourierInputs` without the field `automorphisms`. -/
structure ChartImageFourierInputsFree (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  properSupport : Katz.CoverCharacter.ProperSupportFibreTheorem (fourthCoefficientField ℓ) ℓ
  wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ)
  integralBetti : ProperCurveIntegralBetti ℓ
  chartImage : OuterFourier.SuzukiOnePointChartImage ℓ
  torsors : FiniteHOneTorsorRepresentation ℓ
  gabber : AffineHenselianFiniteHOne ℓ
  properFinite : ProperFiniteHOne ℓ

/-- `NormalChartImageFourierInputs` without the field `automorphisms`. -/
structure NormalChartImageFourierInputsFree (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  properSupport : Katz.CoverCharacter.ProperSupportFibreTheorem (fourthCoefficientField ℓ) ℓ
  wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ)
  integralBetti : ProperCurveIntegralBetti ℓ
  chartImage : OuterFourier.SuzukiNormalChartImage ℓ
  normalization : OuterFourier.ProperNormalizationFiniteHOneSurjective ℓ
  torsors : FiniteHOneTorsorRepresentation ℓ
  gabber : AffineHenselianFiniteHOne ℓ
  properFinite : ProperFiniteHOne ℓ

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
  (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
local notation "T" => fourthCoefficientField ℓ
local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)

/-- `katzSuzukiAffineImageFromChartImage` without `IsometricAutomorphismExtension`,
`CompleteValuationTheory` and `BorelDegreeBound`. -/
theorem katzSuzukiAffineImageFromChartImage_free (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (inputs : ChartImageFourierInputsFree ℓ)
    (ramification : LaurentKummerRamification)
    (exceptional : ExceptionalCharacters n Ebar)
    (rank : WittAiryRank) (swan : WittAirySwan) (rigidity : WittAiryPhysicalRigidity)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (normal : NormalOpenFundamentalSurjectivity) (inertia : AffineBoundaryInertiaGeneration) :
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  exact affineImageFromEtaleChart_free n C K ℓ std (PointCoherence.pointPullbackCoherence T) hn hℓ
    PointCoherence.geometricPointTransport
    (fun κ desc r irred => @onePointChartKernel_free n C κ ℓ _ _ _ hn hℓ
      PointCoherence.geometricPointTransport
      (Katz.CoverCharacter.finiteCoverCompactBaseChange T ℓ inputs.properSupport)
      inputs.wittRank inputs.integralBetti inputs.chartImage inputs.torsors inputs.gabber
      inputs.properFinite desc r irred)
    ramification (borelDegreeBound_of_one_le hn _) exceptional rank swan rigidity subgroup
    invariance normal inertia

/-- **`katzSuzukiAffineImageFromNormalChartImage` without `IsometricAutomorphismExtension`
(field `automorphisms`), `CompleteValuationTheory` and `BorelDegreeBound`.** Same conclusion. -/
theorem katzSuzukiAffineImageFromNormalChartImage_free (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (inputs : NormalChartImageFourierInputsFree ℓ)
    (ramification : LaurentKummerRamification)
    (exceptional : ExceptionalCharacters n Ebar)
    (rank : WittAiryRank) (swan : WittAirySwan) (rigidity : WittAiryPhysicalRigidity)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (normal : NormalOpenFundamentalSurjectivity) (inertia : AffineBoundaryInertiaGeneration) :
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) :=
  katzSuzukiAffineImageFromChartImage_free n C K ℓ std hn hℓ
    { properSupport := inputs.properSupport
      wittRank := inputs.wittRank
      integralBetti := inputs.integralBetti
      chartImage := OuterFourier.onePointChartImage_of_normal inputs.chartImage inputs.normalization
      torsors := inputs.torsors
      gabber := inputs.gabber
      properFinite := inputs.properFinite }
    ramification exceptional rank swan rigidity subgroup invariance normal inertia

/-- `katzSuzukiAffineImageAssembled` (`Full/Assembly/SuzukiHeadline.lean`) without
`automorphisms` and `valued`. `model` is the BLOCKED geometric input; `suzukiMainTheorem`
does not take it. -/
theorem katzSuzukiAffineImageAssembled_free (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (model : SuzukiNormalProperChartModel ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (properSupport : Katz.CoverCharacter.ProperSupportFibreTheorem (fourthCoefficientField ℓ) ℓ)
    (wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ))
    (integralBetti : ProperCurveIntegralBetti ℓ)
    (normalization : ProperNormalizationFiniteHOneSurjective ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (properFinite : ProperFiniteHOne ℓ)
    (ramification : LaurentKummerRamification)
    (exceptional : ExceptionalCharacters n (AlgebraicClosure (fourthCoefficientField ℓ)))
    (rank : WittAiryRank) (swan : WittAirySwan) (rigidity : WittAiryPhysicalRigidity)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (normal : NormalOpenFundamentalSurjectivity) (inertia : AffineBoundaryInertiaGeneration) :
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) :=
  katzSuzukiAffineImageFromNormalChartImage_free n C K ℓ std hn hℓ
    { properSupport := properSupport
      wittRank := wittRank
      integralBetti := integralBetti
      chartImage := suzukiNormalChartImage_of_properModel ℓ properBaseChange gabber model
      normalization := normalization
      torsors := torsors
      gabber := gabber
      properFinite := properFinite }
    ramification exceptional rank swan rigidity subgroup invariance normal inertia

end Suzuki.GrossMonodromy

#print axioms Suzuki.GrossMonodromy.affineImageFromEtaleChart_free
#print axioms Suzuki.GrossMonodromy.katzSuzukiAffineImageFromChartImage_free
#print axioms Suzuki.GrossMonodromy.katzSuzukiAffineImageFromNormalChartImage_free
#print axioms Suzuki.GrossMonodromy.katzSuzukiAffineImageAssembled_free
