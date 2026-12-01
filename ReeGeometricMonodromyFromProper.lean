/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzDefiningFieldArithmetic
import ReeLocalComparisonFromTorsion

/-! The proper specialization is the local input for the original affine
geometric image. Rank, lissity, and one-puncture rigidity are deduced from
the general curve and polynomial Fourier theorems at this endpoint. -/

noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Representation Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization
open Ree.LaurentTower Ree.DefiningField.PrymModel Suzuki.GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4500
set_option maxHeartbeats 750000

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ

def originalReeGeometricImageConclusion (hℓ : ℓ ≠ 3)
    (std : PointedLisseFunctoriality ℓ T)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace) : Prop :=
  letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
  let lisse := fourierGeometricLisse ℓ std
    (katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).1
  let a := realizedOriginalAffine ℓ std lisse (reeOriginalKummerPoint hn)
  let H := (scalarExtension (AlgebraicClosure T) a.basis a.action).toHomUnits.range
  let points := reeStalkMatrixPoint (E := AlgebraicClosure T) (D n) '' H.carrier
  closure points = points ∧ Nonempty (H ≃* ReeMatrixGroup n)

theorem katzOriginalReeGeometricMonodromyOfProper
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (valued : LaurentCompletionTheory) (sp : SignedProperRationalSpecialization hn valued ℓ)
    (models : SmoothProperCurveModelUniqueness) (hilbert : TotallyRamifiedDifferentFormula)
    (hurwitz : OneBranchRiemannHurwitz) (betti : IntegralCurveBettiGenus ℓ)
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
    (reeLocalComparisonFromProper hn valued ℓ sp models hilbert hurwitz betti cover)
    tame subgroup frob openSurj
    (reeKatzAffineOnePunctureRigidity_of_source hn ℓ std lisse hℓ rigidity frob openSurj)
end Ree.RationalEquationField
