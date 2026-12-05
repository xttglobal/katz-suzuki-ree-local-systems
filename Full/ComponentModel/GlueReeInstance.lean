/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.GlueComponentModel
import Full.ChartModel.ReeContraction
import Full.ReeChartImage.ProperModel
import Full.ReeIntegration.BettiEndpoint

/-! # The Ree chart image from per-component geometry (Ree instance)

The proper residue curve is `P₀ = reeResidueProper n k₀ = ∐ₖ GaussianProper.curve`
over the separably closed field `k₀`; the component maps are
`reeComponentContraction n k` (identity on component `k`, the point at infinity
`gaussianInfinityPoint` on every other component).

* `signedAlgebraicChartImage_of_componentModels`: one
  `Ree.ChartImage.ProperChartModel` per component `k`, for the residue map
  `reeResidueOpen ≫ reeComponentContraction n k`, gives `SignedAlgebraicChartImage`.
* `signedAlgebraicChartImage_of_componentGeometry`: the same from
  `Ree.ChartImage.ComponentGeometry` per component (a proper model `𝒞_k` over a
  Henselian local ring with charts, and a universal homeomorphism
  `ν_k : GaussianProper.curve ⟶ (𝒞_k)₀` through which every reduced chart
  factors via `reeComponentContraction n k`), plus the standard
  `UniversalHomeomorphismFiniteHOne`.
* `ReeComponentGeometryExists` is the geometric input. It is supplied by the
  Artin–Schreier component models `𝒞_k` and the maps `ν_k` of `Full/ComponentModel/`
  (`reeComponentGeometryExists_of_charts`, `ReeAssemblyHeadline.lean`).
* `katzOriginalReeGeometricMonodromyOfComponentGeometry`: Theorem 1, Ree half,
  with that input in place of `SignedProperChartModelExists`.
-/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.FiniteCoefficients
  Katz.GaussChartSpecialization Ree.LaurentTower Representation Module
  Ree.DefiningField.PrymModel Suzuki.GrossMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "k₀" => LaurentTower.Constants n
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "m" => signedCompletedChartModels hn std
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero

/-- **The Ree chart image from one proper model per Gaussian component.** -/
theorem signedAlgebraicChartImage_of_componentModels
    (properBaseChange : Ree.ChartImage.ProperHenselianFiniteHOne ℓ)
    (gabber : AffineHenselianFiniteHOne ℓ)
    (models : ∀ k : ReeGaussianLabels n,
      Ree.ChartImage.ProperChartModel m (j₀ ≫ reeComponentContraction n k) j₁ ℓ) :
    SignedAlgebraicChartImage hn std ℓ := by
  classical
  intro r x
  exact Ree.ChartImage.chartImage_of_coproductModels m j₁ ℓ (signedAlgebraicSection hn std)
    (signedAlgebraicSection_splits hn std) properBaseChange
    (fun i r => (signedAlgebraicReduction_bijective hn std ℓ gabber i r).injective)
    (reeResidueComponents n k₀) k₀ (fun _ => GaussianProper.structureMap)
    (fun _ => gaussianInfinityPoint) j₀ models r x

/-- Paper-specific geometry, supplied by the Artin–Schreier component models of
`Full/ComponentModel/` (`reeComponentGeometryExists_of_charts`).

For every Gaussian component `k` of the Ree residue curve: a proper scheme `𝒞_k`
over a Henselian local ring, a map from the generic Ree curve
`Q = InfinityChart.gluedCurve`, charts `Spec B_i ⟶ 𝒞_k` agreeing with the
generic charts, and a morphism `ν_k : GaussianProper.curve ⟶ (𝒞_k)₀` onto the
closed fibre which is integral, universally injective and surjective, such that
the reduction of every chart `i` is
`Spec D_i ⟶ P₀ ⟶ GaussianProper.curve ⟶ (𝒞_k)₀ ⟶ 𝒞_k` through
`reeComponentContraction n k` (chart `k` onto the component, every other chart
to the cusp at infinity).

Construction: `𝒞_k = asModel O 3 M F_k` over `P¹_O`, whose closed fibre is the
Gaussian curve `E_k` with a unibranch cusp at infinity; `ν_k` (`nuC`) is the
normalisation of that cusp. -/
def ReeComponentGeometryExists : Prop :=
  ∀ k : ReeGaussianLabels n,
    Nonempty (Ree.ChartImage.ComponentGeometry m j₀ j₁ (reeComponentContraction n k))

/-- **The Ree chart image from per-component geometry.** -/
theorem signedAlgebraicChartImage_of_componentGeometry
    (invariance : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Ree.ChartImage.ProperHenselianFiniteHOne ℓ)
    (gabber : AffineHenselianFiniteHOne ℓ)
    (geometry : ReeComponentGeometryExists hn std) :
    SignedAlgebraicChartImage hn std ℓ :=
  signedAlgebraicChartImage_of_componentModels hn std ℓ properBaseChange gabber
    fun k => Ree.ChartImage.ComponentGeometry.toModel m j₀ j₁ ℓ invariance (geometry k).some

local notation "T" => primeCoefficientField 3 ℓ

/-- Theorem 1, Ree, from per-component geometry (intermediate form): the hypotheses of
`katzOriginalReeGeometricMonodromyAssembled'` with `geometry` (above)
and the standard `invariance` (Stacks 03SI with 04DF, 099W) in place of
`model : SignedProperChartModelExists`. -/
theorem katzOriginalReeGeometricMonodromyOfComponentGeometry
    (hℓ : ℓ ≠ 3) (std : PointedLisseFunctoriality ℓ T)
    (geometry : ReeComponentGeometryExists hn Katz.laurentCompletionTheory)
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
  katzOriginalReeGeometricMonodromyOfChartImage'_properBetti hn ℓ hℓ std
    Katz.laurentCompletionTheory
    (signedAlgebraicChartImage_of_componentGeometry hn Katz.laurentCompletionTheory ℓ
      invariance properBaseChange gabber geometry)
    torsors gabber finite models Full.Different.ree_totallyRamifiedDifferentFormula hurwitz betti
    cover tame regular frobenius normal fourier rigidity

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.signedAlgebraicChartImage_of_componentModels
#print axioms Ree.RationalEquationField.signedAlgebraicChartImage_of_componentGeometry
#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfComponentGeometry
