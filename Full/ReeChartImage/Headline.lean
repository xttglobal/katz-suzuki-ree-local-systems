/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ReeChartImage.ProperModel
import ReeGeometricMonodromyFromCharts

/-! # Theorem 1 (Ree half) without the paper's chart-image hypothesis

The conclusion `originalReeGeometricImageConclusion` of
`katzOriginalReeGeometricMonodromyOfChartImage`, with the hypothesis
`image : SignedAlgebraicChartImage` replaced by

* `properBaseChange : Ree.ChartImage.ProperHenselianFiniteHOne ℓ` (standard:
  Stacks Lemma 59.85.1, Tag 0A5G, with Tag 099W), and
* `model : SignedProperChartModelExists hn valued ℓ`, which is **BLOCKED**
  (paper-specific geometry: a proper model of the generic curve compatible with
  the charts; see its docstring).

All other hypotheses are those of the version-1 theorem. This intermediate endpoint is
superseded by `reeMainTheorem` (`MainTheorem.lean`), which does not take `model`. -/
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

/-- Theorem 1, Ree half, from a proper model of the generic curve (BLOCKED input
`model`) and standard results. -/
theorem katzOriginalReeGeometricMonodromyOfProperModel
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (valued : LaurentCompletionTheory)
    (model : SignedProperChartModelExists hn valued ℓ)
    (properBaseChange : Ree.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : IntegralCurveBettiGenus ℓ) (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
    (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ std fourier :=
  katzOriginalReeGeometricMonodromyOfChartImage hn ℓ hℓ std valued
    (signedAlgebraicChartImage_of_properModel hn valued ℓ properBaseChange gabber model)
    torsors gabber finite models hilbert hurwitz betti cover tame subgroup frob openSurj
    fourier rigidity

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.signedAlgebraicChartImage_of_properModel
#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfProperModel
