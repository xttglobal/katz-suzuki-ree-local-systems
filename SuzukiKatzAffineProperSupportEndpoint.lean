/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKatzAffineProjectiveEndpoint
import SuzukiPointTransportSource
import SuzukiProperSupportFibreSource

/-! Original Suzuki affine monodromy from the étale Fourier comparison
and the projective model of the outer cover, with functorial point
transport and a single proper-support comparison. -/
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
structure ProperSupportFourierInputs (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  automorphisms : ChartInertia.IsometricAutomorphismExtension
  properSupport : Katz.CoverCharacter.ProperSupportFibreTheorem (fourthCoefficientField ℓ) ℓ
  wittRank : ReducedWittCompactRank ℓ (fourthCoefficientField ℓ)
  integralBetti : ProperCurveIntegralBetti ℓ
  nearby : Katz.GaussChartSpecialization.SmoothNearbyCyclesComparison

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
  (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
local notation "T" => fourthCoefficientField ℓ
local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)

theorem katzSuzukiAffineImageFromProperSupport (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (inputs : ProperSupportFourierInputs ℓ)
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
  exact katzSuzukiAffineImageFromProjectiveSources n C K ℓ std (PointCoherence.pointPullbackCoherence T)
    hn hℓ
    { transport := PointCoherence.geometricPointTransport
      automorphisms := inputs.automorphisms
      finiteCover := Katz.CoverCharacter.finiteCoverCompactBaseChange T ℓ inputs.properSupport
      wittRank := inputs.wittRank
      integralBetti := inputs.integralBetti
      nearby := inputs.nearby }
    valued ramification table exceptional rank swan rigidity subgroup invariance normal inertia

end Suzuki.GrossMonodromy
