/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometricMonodromyFromAdicTorsors
import FiniteEtaleBoundaryExactness

/-! The original geometric image of the Ree Fourier family, using the
standard open/closed exact sequence of étale abelian sheaves. The
finite-coefficient adic torsor comparison remains an explicit input. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.AnalyticSite Katz.FiniteCoefficients
open Katz.GaussChartSpecialization Ree.LaurentTower Ree.DefiningField.PrymModel Suzuki.GrossMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
set_option Elab.async false
universe u v w
variable {n : ℕ} (hn : 1 ≤ n) (valued : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "E" => primeCoefficientField 3 ℓ

theorem katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision
    (hℓ : ℓ ≠ 3) (pointed : PointedLisseFunctoriality ℓ E)
    (excision : EtaleFinitePointOpenClosedExactness)
    (henselian : HenselianFiniteEtaleEquivalence)
    (cyclic : ∀ r : ℕ+, FiniteCyclicAffineTorsorRealization ℓ r)
    (comparison : ∀ r : ℕ+, SignedFiniteAdicTorsorComparison.{u,v,w} hn valued ℓ r henselian (cyclic r))
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : IntegralCurveBettiGenus ℓ) (cover : Katz.CoverCharacter.ProperSupportFibreTheorem E ℓ)
    (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
    (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ pointed fourier :=
  katzOriginalReeGeometricMonodromyOfAdicTorsors hn valued ℓ hℓ pointed
    (smoothFiniteBoundaryLocalization_of_etaleExactness ℓ excision) henselian cyclic comparison
    finite models hilbert hurwitz betti cover tame subgroup frob openSurj fourier rigidity

end Ree.RationalEquationField
