/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Assembly.ReeHeadline
import Full.Mathlib.BettiUnify

/-! # The Ree endpoint on the Suzuki Betti input

`IntegralCurveBettiGenus ℓ` enters the Ree endpoint at exactly one point: the
application `betti k (prymCubicField f)` inside `onePoleArtinSchreierCompactHOne`
(`ReePrymRamificationBetti.lean:53`). The path from there to the intermediate
endpoint `katzOriginalReeGeometricMonodromyAssembled` is

`onePoleArtinSchreierCompactHOne` → `reeLocalComparisonFromProper`
(`ReeLocalComparisonFromTorsion.lean`) → `katzOriginalReeGeometricMonodromyOfProper`
(`ReeGeometricMonodromyFromProper.lean`) → `katzOriginalReeGeometricMonodromyOfChartImage`
(`ReeGeometricMonodromyFromCharts.lean`, which also calls `onePoleArtinSchreierCompactHOne`
directly for `rank`) → `katzOriginalReeGeometricMonodromyOfChartImage'`
(`Full/Fundamental/ReeEndpoint.lean`) → `katzOriginalReeGeometricMonodromyAssembled`
(`Full/Assembly/ReeHeadline.lean`).

Each is restated below with `betti : Suzuki.ProperCurveIntegralBetti ℓ`, using
`onePoleArtinSchreierCompactHOne_ofProper` (`Full/Mathlib/BettiUnify.lean`). The
proofs are the originals with that one argument swapped. -/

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

/-- `reeLocalComparisonFromProper` with the Suzuki Betti input. -/
def reeLocalComparisonFromProper_properBetti (std : LaurentCompletionTheory)
    (sp : SignedProperRationalSpecialization hn std ℓ)
    (models : SmoothProperCurveModelUniqueness) (hilbert : TotallyRamifiedDifferentFormula)
    (hurwitz : OneBranchRiemannHurwitz) (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ) :
    ReeLocalComparisonAt hn std ℓ :=
  ⟨Or.inr sp, onePoleArtinSchreierCompactHOne_ofProper ℓ T models hilbert hurwitz betti, cover⟩

/-- `katzOriginalReeGeometricMonodromyOfProper` with the Suzuki Betti input. -/
theorem katzOriginalReeGeometricMonodromyOfProper_properBetti
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (valued : LaurentCompletionTheory) (sp : SignedProperRationalSpecialization hn valued ℓ)
    (models : SmoothProperCurveModelUniqueness) (hilbert : TotallyRamifiedDifferentFormula)
    (hurwitz : OneBranchRiemannHurwitz) (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
    (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ std fourier := by
  letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
  let lisse := fourierGeometricLisse ℓ std
    (katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).1
  exact katzOriginalReeGeometricMonodromy hn ℓ std lisse valued
    (reeLocalComparisonFromProper_properBetti hn ℓ valued sp models hilbert hurwitz betti cover)
    tame subgroup frob openSurj
    (reeKatzAffineOnePunctureRigidity_of_source hn ℓ std lisse hℓ rigidity frob openSurj)

/-- `katzOriginalReeGeometricMonodromyOfChartImage` with the Suzuki Betti input. -/
theorem katzOriginalReeGeometricMonodromyOfChartImage_properBetti
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (valued : LaurentCompletionTheory) (image : SignedAlgebraicChartImage hn valued ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
    (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ std fourier := by
  let c := reeSignedCompletion hn valued
  let sv := signedChartCompleteUnit hn c.embed
  letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
  letI := reeGoodCoefficientPrime ℓ c.L hℓ
  letI (r : ℕ) : Finite (ellAdicFiniteHOne (InfinityChart.gluedCurve n (sv : c.L) sv.ne_zero) ℓ r) :=
    finite (InfinityChart.gluedStructure n (sv : c.L) sv.ne_zero) r
  have rank : OnePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ] :=
    onePoleArtinSchreierCompactHOne_ofProper ℓ ℚ_[ℓ] models hilbert hurwitz betti
  exact katzOriginalReeGeometricMonodromyOfProper_properBetti hn ℓ hℓ std valued
    (signedProperOfAlgebraicChartImage hn valued ℓ rank torsors gabber image)
    models hilbert hurwitz betti cover tame subgroup frob openSurj fourier rigidity

/-- `katzOriginalReeGeometricMonodromyOfChartImage'` (Suzuki-side fundamental-group inputs)
with the Suzuki Betti input. -/
theorem katzOriginalReeGeometricMonodromyOfChartImage'_properBetti
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (valued : LaurentCompletionTheory) (image : SignedAlgebraicChartImage hn valued ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ std fourier :=
  katzOriginalReeGeometricMonodromyOfChartImage_properBetti hn ℓ hℓ std valued image torsors
    gabber finite models hilbert hurwitz betti cover tame
    (Katz.FullFundamental.pointedPowerCoverSubgroup_of_connectedRegular regular)
    (Katz.FullFundamental.affinePowerFundamentalInvariance_of_frobeniusFactor invariance)
    (Katz.FullFundamental.affineOpenFundamentalSurjectivity_of_normalOpen normal)
    fourier rigidity

/-- Theorem 1, Ree, intermediate endpoint (superseded by `reeMainTheorem`, `MainTheorem.lean`):
the hypotheses of `katzOriginalReeGeometricMonodromyAssembled` with
`betti : Suzuki.ProperCurveIntegralBetti ℓ` in place of `IntegralCurveBettiGenus ℓ`.
`model` is the BLOCKED geometric input (`Full/ReeChartImage/ProperModel.lean`). -/
theorem katzOriginalReeGeometricMonodromyAssembled'
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (model : SignedProperChartModelExists hn Katz.laurentCompletionTheory ℓ)
    (properBaseChange : Ree.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ std fourier :=
  katzOriginalReeGeometricMonodromyOfChartImage'_properBetti hn ℓ hℓ std
    Katz.laurentCompletionTheory
    (signedAlgebraicChartImage_of_properModel hn Katz.laurentCompletionTheory ℓ
      properBaseChange gabber model)
    torsors gabber finite models Full.Different.ree_totallyRamifiedDifferentFormula hurwitz betti
    cover tame regular invariance normal fourier rigidity

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfChartImage_properBetti
#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfChartImage'_properBetti
#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyAssembled'
