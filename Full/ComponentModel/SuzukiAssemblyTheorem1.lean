/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiAssemblyNu
import Full.Assembly.Theorem1

/-! # Theorem 1, Suzuki, from per-component geometry

`suzukiTheorem1` (`Full/Assembly/Theorem1.lean`) with `model : SuzukiNormalProperChartModel ℓ`
replaced by:
* `nu0 : SuzukiNu0Properties` (proved as `suzukiNu0Properties`: `Nu.nu0` integral, universally injective, surjective);
* `charts : SuzukiChartsReduce` (proved as `suzukiChartsReduce`: `suzukiChart`, `suzukiChart_generic_affine`,
  and the reduce identity `suzukiChart_reduce_ne`, `suzukiOwnReduce`);
* `homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ` (standard: Stacks 03SI
  with 04DF, read through 099W).

`suzukiMainTheorem` (`Full/Assembly/MainTheorem.lean`) is this theorem with `nu0` and `charts`
supplied.
-/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.WittAiry Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Suzuki.SuzukiEndpoint Suzuki.OuterFourier Suzuki.ComponentModel.Assembly
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
local notation "K₀" => GeometricConstants

/-- Theorem 1, Suzuki, from per-component geometry, with `nu0` and `charts` as arguments
(`suzukiMainTheorem` supplies them). -/
theorem suzukiTheorem1OfComponentGeometry (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (canonical : Katz.FullLisse.CanonicalPointedRealization ℓ (fourthCoefficientField ℓ))
    (nu0 : SuzukiNu0Properties) (charts : SuzukiChartsReduce)
    (homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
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
    let std := Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) :=
  katzSuzukiAffineImageFromNormalChartImage_free n C K ℓ _ hn hℓ
    { properSupport := properSupport
      wittRank := wittRank
      integralBetti := integralBetti
      chartImage := suzukiNormalChartImage_of_pieces ℓ homeomorphism properBaseChange gabber nu0 charts
      normalization := normalization
      torsors := torsors
      gabber := gabber
      properFinite := properFinite }
    ramification exceptional rank swan rigidity subgroup invariance normal inertia

end Suzuki.GrossMonodromy

#print axioms Suzuki.GrossMonodromy.suzukiTheorem1OfComponentGeometry
