/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKatzAffineSourceTheorem
import SuzukiGrossPlaneMatrixActionSource
import SuzukiGrossPlaneFibreOrbitsSource

/-! The image on the original affine Witt–Airy sheaf, using the concrete
matrix quotient and the orbit comparisons on both completed Laurent
charts. -/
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
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
  (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
  (reflects : FrobeniusReflectsLisse (fourthCoefficientField ℓ))
  (coherence : PointSectionPullbackCoherence (fourthCoefficientField ℓ))
  (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ)
local notation "T" => fourthCoefficientField ℓ
local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)

include reflects coherence changeBase scale in
theorem katzSuzukiAffineImageFromPlane (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (inputs : FourierComparisonInputs ℓ)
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
  have orbits := GrossPlane.closureCompleteFibreOrbits n C valued inputs.automorphisms
  let P := GrossPlane.explicitPublishedSuzukiCover n hn C.value (orbits _)
  exact katzSuzukiAffineMonodromyFromSources n C K ℓ std reflects coherence changeBase scale hn hℓ
    P inputs valued (orbits _) ramification table exceptional rank swan rigidity subgroup invariance normal inertia

end Suzuki.GrossMonodromy
