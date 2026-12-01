/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometricMonodromyFromCharts
import ReeSignedFiniteMiedaDiagram

/-! The finite comparison diagrams on the signed charts imply the
geometric monodromy group of the original affine Ree sheaf. Existence of
the signed diagrams at each positive level is an explicit input. -/
noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Representation Module
open Katz.AnalyticSite Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Ree.LaurentTower Ree.DefiningField.PrymModel Suzuki.GrossMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
universe u v w
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ
local notation "P₀" => reeResidueProper n (LaurentTower.Constants n)

theorem katzOriginalReeGeometricMonodromyOfFiniteMieda
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T) (valued : LaurentCompletionTheory)
    (localization : SmoothFiniteBoundaryLocalization ℓ) (coefficient : FiniteBigEtaleComparison P₀ ℓ)
    (diagram : ∀ r : ℕ+, SignedFiniteMiedaDiagram.{u,v,w} hn valued ℓ r)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : IntegralCurveBettiGenus ℓ) (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
    (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ std fourier := by
  letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
  exact katzOriginalReeGeometricMonodromyOfChartImage hn ℓ hℓ std valued
    (signedAlgebraicChartImageOfFiniteMieda hn valued ℓ localization coefficient diagram)
    torsors gabber finite models hilbert hurwitz betti cover tame subgroup frob openSurj fourier rigidity

end Ree.RationalEquationField
