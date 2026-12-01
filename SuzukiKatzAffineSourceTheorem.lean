/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKummerInertiaDescent
import SuzukiOriginalRigiditySource
import SuzukiOrdinaryGrossFillingSource

/-! Geometric affine Suzuki monodromy from the Fourier rank, pure-break
and rigidity theorems, the ramification of Gross's cover, the finite
character table and the local cohomological comparison. -/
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
theorem katzSuzukiAffineMonodromyFromSources (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (P : PublishedSuzukiCover n C.value) (inputs : FourierComparisonInputs ℓ)
    (valued : CompleteValuationTheory)
    (orbits : CompleteFibreInertiaOrbits (k := GeometricConstants) inverseGrossParameter C.value)
    (ramification : LaurentKummerRamification) (table : BorelDegreeBound n Ebar)
    (exceptional : ExceptionalCharacters n Ebar)
    (rank : WittAiryRank) (swan : WittAirySwan) (rigidity : WittAiryPhysicalRigidity)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (normal : NormalOpenFundamentalSurjectivity) (inertia : AffineBoundaryInertiaGeneration) :
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
  let lisseD := katzDescendedOpen_lisse n ℓ std reflects lisse changeBase scale
  let desc := realizedDescendedAction n C ℓ std lisseD coherence
  let rankD := descendedAmbientRank n C ℓ std lisseD
  letI : ∀ κ, FiniteDimensional T (descendedChartModule n C ℓ κ) := fun κ =>
    Module.Finite.of_basis (descendedAmbientBasis n C ℓ std lisseD κ)
  have absIrred := pointedDescendedInertiaIrreducible n C K ℓ std reflects coherence lisse changeBase scale
    subgroup invariance hn hℓ valued inputs.automorphisms swan
  have finiteIrred (κ : K₀ˣ) := closureStalkIrreducible_of_absolute n C κ ℓ (desc κ) (rankD κ)
    inputs.transport (absIrred κ)
  exact katzSuzukiPointedAffineImage n C K ℓ std reflects coherence lisse changeBase scale hn hℓ
    P inputs valued orbits ramification table exceptional finiteIrred absIrred subgroup invariance
    (closureGrossFilling_of_affineInertia n C K P subgroup normal inertia valued inputs.automorphisms)
    (closureOriginalOnePunctureRigidity_of_source n C K ℓ P subgroup invariance std lisse hn hℓ
      valued inputs.automorphisms normal rigidity) normal

end Suzuki.GrossMonodromy
