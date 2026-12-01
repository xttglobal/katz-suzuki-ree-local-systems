/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiProjectiveChartKernelSource

/-! Original Suzuki affine monodromy from the étale Fourier comparison
and the projective model of the outer cover. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.WittAiry Module
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 5000
local notation "K₀" => GeometricConstants

/-- Inputs for the local geometric calculation. -/
structure ProjectiveFourierInputs (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  transport : InertiaPoint.GeometricPointTransport
  automorphisms : ChartInertia.IsometricAutomorphismExtension
  finiteCover : Katz.CoverCharacter.FiniteCoverCompactBaseChange ℓ (fourthCoefficientField ℓ)
  wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ)
  integralBetti : ProperCurveIntegralBetti ℓ
  nearby : Katz.GaussChartSpecialization.SmoothNearbyCyclesComparison

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
  (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
  (coherence : PointSectionPullbackCoherence (fourthCoefficientField ℓ))
local notation "T" => fourthCoefficientField ℓ
local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)

include coherence in
theorem katzSuzukiAffineImageFromProjectiveSources (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (inputs : ProjectiveFourierInputs ℓ)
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
  exact affineImageFromEtaleChart n C K ℓ std coherence hn hℓ inputs.transport inputs.automorphisms valued
    (fun κ desc r irred => @projectiveChartKernel n C κ ℓ _ _ _ valued hn hℓ inputs.transport
      inputs.automorphisms inputs.finiteCover inputs.wittRank inputs.integralBetti inputs.nearby desc r irred)
    ramification table exceptional rank swan rigidity subgroup invariance normal inertia

end Suzuki.GrossMonodromy
