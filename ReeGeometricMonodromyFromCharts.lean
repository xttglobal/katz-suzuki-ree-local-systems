/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometricMonodromyFromProper
import ReeAlgebraicProperSpecialization

/-! The affine geometric image from one finite-coefficient question on
ordinary scheme restrictions. The existence of a simultaneous extension
from the generic proper curve is an explicit hypothesis. -/
noncomputable section
namespace Katz.FiniteCoefficients
open AlgebraicGeometry CategoryTheory Ladic

/-- Finiteness of proper cohomology with finite constant coefficients. Apply
constructibility of the proper direct image over a geometric point (Stacks
Project, Tag 0GL0), and the étale–pro-étale comparison (Tag 099R). -/
def ProperFiniteHOne (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {L : Type} [Field L] [IsAlgClosed L] [NeZero (ℓ : L)] {P : Scheme.{0}}
    (p : P ⟶ Spec (.of L)) [IsProper p] (r : ℕ), Finite (ellAdicFiniteHOne P ℓ r)

end Katz.FiniteCoefficients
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

theorem katzOriginalReeGeometricMonodromyOfChartImage
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (valued : LaurentCompletionTheory) (image : SignedAlgebraicChartImage hn valued ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : IntegralCurveBettiGenus ℓ) (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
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
    onePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ] models hilbert hurwitz betti
  exact katzOriginalReeGeometricMonodromyOfProper hn ℓ hℓ std valued
    (signedProperOfAlgebraicChartImage hn valued ℓ rank torsors gabber image)
    models hilbert hurwitz betti cover tame subgroup frob openSurj fourier rigidity

end Ree.RationalEquationField
