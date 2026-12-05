/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeAssemblyStatement
import Full.ComponentModel.ReeAssemblyComponents

/-! # Ree assembly: `ReeComponentGeometryExists` and Theorem 1 (Ree) from the chart inputs

* `reeComponentGeometryExists_of_charts`: the chart inputs `ReeOriginCharts` and
  `ReeSheetCharts p β` (all `p, β`) give `ReeComponentGeometryExists` (the geometric input of
  `GlueReeInstance.lean`); the component models are `asModel O₁ 3 M F` with
  `F = originModelPhaseO` (origin) and the sheet phases `d.F` (critical sheets), proper by
  `asStructure_proper`, over the Henselian `O₁`, with `ν = nuC` (universal homeomorphism).
* `signedAlgebraicChartImage_of_charts`: `SignedAlgebraicChartImage` from the chart inputs and
  the standard inputs (Stacks 03SI/04DF/099W, 0A5G, 09ZI).
* `katzOriginalReeGeometricMonodromyOfCharts`: Theorem 1, Ree, with `geometry` replaced by the
  chart Props; these are proved (`reeCharts_of_inputs`, `ReeChartsClosed.lean`), and
  `reeMainTheorem` (`MainTheorem.lean`) applies this theorem to them.
-/
noncomputable section
namespace Ree.RationalEquationField
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz
  Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower Representation Module
  Ree.DefiningField.PrymModel Suzuki.GrossMonodromy Katz.ComponentModel Ree.ComponentModel
  Ree.ComponentModel.Assembly Ree.InfinityChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

variable {n : ℕ} (hn : 1 ≤ n)

theorem scaleExponent_pred_succ : scaleExponent n - 1 + 1 = scaleExponent n :=
  Nat.sub_add_cancel (scaleExponent_pos n)

theorem sq_natDegree_le_scale :
    (X ^ 2 : (Ree.LaurentTower.Constants n)[X]).natDegree ≤ 3 * scaleExponent n := by
  rw [natDegree_X_pow]
  have := scaleExponent_pos n
  omega

/-- **`ReeComponentGeometryExists` from the chart inputs.** -/
theorem reeComponentGeometryExists_of_charts (std : LaurentCompletionTheory)
    (origin : ReeOriginCharts hn std) (sheets : ∀ p β, ReeSheetCharts hn std p β) :
    ReeComponentGeometryExists hn std := by
  intro k
  cases k with
  | none =>
    exact originGeometry_of_pieces n (reeSignedCompletion hn std) (scaleExponent n - 1)
      (scaleExponent n) scaleExponent_pred_succ _ _ _ sq_natDegree_le_scale _ _ _ origin.1 origin.2
  | some pb =>
    obtain ⟨p, β⟩ := pb
    obtain ⟨d, hred, cusps, split⟩ := sheets p β
    exact sheetGeometry_of_pieces n (reeSignedCompletion hn std) (scaleExponent n - 1)
      (scaleExponent n) scaleExponent_pred_succ _ _ hred sq_natDegree_le_scale _ _ _ p β cusps split

/-- **The Ree chart image from the chart inputs** (standard inputs: Stacks 03SI with 04DF and
099W, proper base change 0A5G, Gabber 09ZI). -/
theorem signedAlgebraicChartImage_of_charts (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
    (invariance : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Ree.ChartImage.ProperHenselianFiniteHOne ℓ)
    (gabber : AffineHenselianFiniteHOne ℓ)
    (origin : ReeOriginCharts hn std) (sheets : ∀ p β, ReeSheetCharts hn std p β) :
    SignedAlgebraicChartImage hn std ℓ :=
  signedAlgebraicChartImage_of_componentGeometry hn std ℓ invariance properBaseChange gabber
    (reeComponentGeometryExists_of_charts hn std origin sheets)

set_option hygiene false in
local notation "T" => primeCoefficientField 3 ℓ

/-- **Theorem 1, Ree**, with the component geometry discharged: the hypotheses of
`katzOriginalReeGeometricMonodromyOfComponentGeometry` with `geometry` replaced by the chart
inputs `ReeOriginCharts` and `ReeSheetCharts`. -/
theorem katzOriginalReeGeometricMonodromyOfCharts (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (origin : ReeOriginCharts hn Katz.laurentCompletionTheory)
    (sheets : ∀ p β, ReeSheetCharts hn Katz.laurentCompletionTheory p β)
    (invariance : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Ree.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (frobenius : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ std fourier :=
  katzOriginalReeGeometricMonodromyOfComponentGeometry hn ℓ hℓ std
    (reeComponentGeometryExists_of_charts hn Katz.laurentCompletionTheory origin sheets)
    invariance properBaseChange torsors gabber finite models hurwitz betti cover tame regular
    frobenius normal fourier rigidity

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeComponentGeometryExists_of_charts
#print axioms Ree.RationalEquationField.signedAlgebraicChartImage_of_charts
#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfCharts
