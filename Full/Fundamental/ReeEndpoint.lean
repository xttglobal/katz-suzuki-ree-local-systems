/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometricMonodromyFromCharts
import ReeGeometricMonodromyFromEtaleBoundary
import Full.Fundamental.AffinePowerInvariance
import Full.Fundamental.AffineOpenSurjectivity
import Full.Fundamental.PowerCoverSubgroup

/-!
# The Ree endpoints on the Suzuki-side fundamental-group inputs

The version-1 Ree endpoints took `Katz.PointedPowerCoverSubgroup`,
`Katz.AffinePowerFundamentalInvariance` and `Katz.AffineOpenFundamentalSurjectivity`. These follow
from the Suzuki-side `ConnectedRegularCoverSubgroup`, `FrobeniusFactorEtaleInvariance` and
`NormalOpenFundamentalSurjectivity` (files `PowerCoverSubgroup`, `AffinePowerInvariance`,
`AffineOpenSurjectivity`), so both families now share one set of three fundamental-group inputs.
-/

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

/-- `katzOriginalReeGeometricMonodromyOfChartImage` with the three Ree-only
fundamental-group hypotheses replaced by the Suzuki-side ones. -/
theorem katzOriginalReeGeometricMonodromyOfChartImage'
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (valued : LaurentCompletionTheory) (image : SignedAlgebraicChartImage hn valued ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : IntegralCurveBettiGenus ℓ) (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ std fourier :=
  katzOriginalReeGeometricMonodromyOfChartImage hn ℓ hℓ std valued image torsors gabber finite
    models hilbert hurwitz betti cover tame
    (Katz.FullFundamental.pointedPowerCoverSubgroup_of_connectedRegular regular)
    (Katz.FullFundamental.affinePowerFundamentalInvariance_of_frobeniusFactor invariance)
    (Katz.FullFundamental.affineOpenFundamentalSurjectivity_of_normalOpen normal)
    fourier rigidity

universe u v w

/-- The same replacement for `katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision`
(the version-1 Ree endpoint of Theorem 1). -/
theorem katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision'
    (valued : LaurentCompletionTheory)
    (hℓ : ℓ ≠ 3) (pointed : PointedLisseFunctoriality ℓ T)
    (excision : Katz.AnalyticSite.EtaleFinitePointOpenClosedExactness)
    (henselian : HenselianFiniteEtaleEquivalence)
    (cyclic : ∀ r : ℕ+, FiniteCyclicAffineTorsorRealization ℓ r)
    (comparison : ∀ r : ℕ+,
      SignedFiniteAdicTorsorComparison.{u,v,w} hn valued ℓ r henselian (cyclic r))
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : IntegralCurveBettiGenus ℓ) (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ pointed fourier :=
  katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision hn valued ℓ hℓ pointed excision
    henselian cyclic comparison finite models hilbert hurwitz betti cover tame
    (Katz.FullFundamental.pointedPowerCoverSubgroup_of_connectedRegular regular)
    (Katz.FullFundamental.affinePowerFundamentalInvariance_of_frobeniusFactor invariance)
    (Katz.FullFundamental.affineOpenFundamentalSurjectivity_of_normalOpen normal)
    fourier rigidity

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfChartImage'
#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision'
