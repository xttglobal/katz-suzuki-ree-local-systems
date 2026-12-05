/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ReeIntegration.BettiEndpoint
import Full.SuzukiIntegration.Endpoint
import Full.Lisse.Reduction
import Full.CurveModel.Final

/-! # Theorem 1 (both families): intermediate endpoints

This file states the two halves of Theorem 1 at an intermediate stage; `MainTheorem.lean`
supersedes it. Compared with the version-1 endpoints (`katzSuzukiAffineImageFromProperSupport`,
`katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision`):

* the paper's own comparison hypotheses (`SmoothNearbyCyclesComparison`,
  `SignedFiniteAdicTorsorComparison`) are gone; in their place each family takes a proper model
  of its generic curve compatible with the charts (`SuzukiNormalProperChartModel`,
  `SignedProperChartModelExists`, BLOCKED) and Stacks Tag 0A5G (`ProperHenselianFiniteHOne`);
* removed: `LaurentCompletionTheory`, `TotallyRamifiedDifferentFormula`,
  `EtaleFinitePointOpenClosedExactness` and `SmoothProperCurveModelUniqueness` (proved), and
  `CompleteValuationTheory`, `IsometricAutomorphismExtension`, `BorelDegreeBound` (every use
  proved); the Ree-only fundamental-group inputs and `IntegralCurveBettiGenus` are derived from
  the Suzuki-side ones and `ProperCurveIntegralBetti`;
* `PointedLisseFunctoriality` is replaced by `CanonicalPointedRealization`, which is equivalent to
  it as an existence statement (`Katz.FullLisse.nonempty_canonical_iff`); the `pullLisse`,
  `descendLisse` and `twoPullbacks` fields of the former are proved.

`HYPOTHESES.md` lists the other hypotheses with their sources (§1, §2) and the two proper chart
models (§3.1). -/

noncomputable section

/-- The two copies of Stacks Tag 0A5G are the same proposition. -/
theorem properHenselianFiniteHOne_ree_iff_suzuki (ℓ : ℕ) [Fact ℓ.Prime] :
    Ree.ChartImage.ProperHenselianFiniteHOne ℓ ↔ Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ :=
  Iff.rfl

namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Representation Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Ree.LaurentTower Ree.DefiningField.PrymModel Suzuki.GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ

/-- Theorem 1, Ree, with the BLOCKED proper chart model `model`. Superseded by `reeMainTheorem`. -/
theorem reeTheorem1
    (hℓ : ℓ ≠ 3) (canonical : Katz.FullLisse.CanonicalPointedRealization ℓ T)
    (model : SignedProperChartModelExists hn Katz.laurentCompletionTheory ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ)
    (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ
      (Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical) fourier :=
  katzOriginalReeGeometricMonodromyAssembled' hn ℓ hℓ _ model
    ((properHenselianFiniteHOne_ree_iff_suzuki ℓ).mpr properBaseChange)
    torsors gabber finite Full.CurveModel.smoothProperCurveModelUniqueness hurwitz betti cover tame
    regular invariance normal fourier rigidity

end Ree.RationalEquationField

namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.WittAiry Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Suzuki.SuzukiEndpoint Suzuki.OuterFourier
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)] [Fintype (SuzukiField n)ˣ]
local notation "K₀" => GeometricConstants

/-- Theorem 1, Suzuki, with the BLOCKED proper chart model `model`. Superseded by
`suzukiMainTheorem`. -/
theorem suzukiTheorem1 (hn : 1 ≤ n) (hℓ : ℓ ≠ 2)
    (canonical : Katz.FullLisse.CanonicalPointedRealization ℓ (fourthCoefficientField ℓ))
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
    let std := Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical
    let lisse := suzukiWittAiry_lisse (k := K₀) n ℓ hn hℓ rank
    let native := katzOriginalAffinePowerStalks n ℓ std lisse (closureKummerAffinePoint n C K)
    ∃ γ : K₀ˣ, let H := (closureOriginalAffineRepresentation n C K ℓ native γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) :=
  katzSuzukiAffineImageAssembled_free n C K ℓ _ hn hℓ model properBaseChange properSupport
    wittRank integralBetti normalization torsors gabber properFinite ramification exceptional
    rank swan rigidity subgroup invariance normal inertia

end Suzuki.GrossMonodromy

#print axioms properHenselianFiniteHOne_ree_iff_suzuki
#print axioms Ree.RationalEquationField.reeTheorem1
#print axioms Suzuki.GrossMonodromy.suzukiTheorem1
