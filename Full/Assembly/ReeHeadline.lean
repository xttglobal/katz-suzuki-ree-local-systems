/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Fundamental.ReeEndpoint
import Full.ReeChartImage.ProperModel
import Full.Mathlib.LaurentCompletion
import Full.Different.TotallyRamifiedDifferentBridge

/-! # The Ree half of Theorem 1, assembled (intermediate endpoint)

Starting from the library endpoint `katzOriginalReeGeometricMonodromyOfChartImage`, the following
hypotheses are removed:

* `LaurentCompletionTheory` is the theorem `Katz.laurentCompletionTheory`;
* `TotallyRamifiedDifferentFormula` is `Full.Different.ree_totallyRamifiedDifferentFormula`;
* `PointedPowerCoverSubgroup`, `AffinePowerFundamentalInvariance` and
  `AffineOpenFundamentalSurjectivity` follow from the Suzuki-side
  `ConnectedRegularCoverSubgroup`, `FrobeniusFactorEtaleInvariance` and
  `NormalOpenFundamentalSurjectivity`, so both families share these three inputs.

The paper's simultaneous restriction lemma `SignedAlgebraicChartImage` is no longer a
hypothesis. It is derived from the standard `Ree.ChartImage.ProperHenselianFiniteHOne`
(Stacks Project, Tag 0A5G) and one geometric input, `SignedProperChartModelExists`: a proper
model of the generic curve compatible with the charts. That input is BLOCKED here;
`reeMainTheorem` (`MainTheorem.lean`) does not need it. -/

noncomputable section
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

/-- Theorem 1, Ree, intermediate form (superseded by `reeMainTheorem`). The geometric image of
Katz's original affine Fourier sheaf is the Ree group, from the standard inputs listed and the
BLOCKED geometric input `model`. -/
theorem katzOriginalReeGeometricMonodromyAssembled
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (model : SignedProperChartModelExists hn Katz.laurentCompletionTheory ℓ)
    (properBaseChange : Ree.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hurwitz : OneBranchRiemannHurwitz)
    (betti : IntegralCurveBettiGenus ℓ) (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ std fourier :=
  katzOriginalReeGeometricMonodromyOfChartImage' hn ℓ hℓ std Katz.laurentCompletionTheory
    (signedAlgebraicChartImage_of_properModel hn Katz.laurentCompletionTheory ℓ
      properBaseChange gabber model)
    torsors gabber finite models Full.Different.ree_totallyRamifiedDifferentFormula hurwitz betti
    cover tame regular invariance normal fourier rigidity

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyAssembled
