/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeAlgebraicChartAction
import ReeChartHenselianHOne
import ReeSignedAnalyticTests

/-! Gabber's finite-coefficient rigidity for an affine Henselian pair
applies to the signed integral chart and its reduction. This yields
equivariance for every transition of the Ree chart models. -/
noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "m" => signedCompletedChartModels hn std
local notation "k₀" => LaurentTower.Constants n
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "γ" => signedCompletedValuedTower hn std
local notation "hγ" => signedCompletedValuedTower_firstField hn std
local notation "par" => (γ (originalClusterS n))⁻¹
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero
attribute [local instance] ground groundVal chartFree chartFinite

theorem signedAlgebraicReduction_bijective (gabber : AffineHenselianFiniteHOne ℓ) (i : ChartLabels n) (r : ℕ) :
    Function.Bijective (ellAdicFiniteCohomologyPullback (signedAlgebraicReduction hn std i) ℓ r 1) :=
  boundedChartReduction_finiteHOne_bijective (signedCompletedGaussReduction hn std)
    (originalReeChosenModels hn v₁ c₀ γ hγ i) par
    (signedChartParameter_ne hn std) (signedChartParameter_lt hn std) gabber r

attribute [local irreducible] compactPairChartNaturality
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3000000

theorem signedAlgebraicChartEquivariance_of_gabber (gabber : AffineHenselianFiniteHOne ℓ) :
    compactPairChartNaturality m (signedAlgebraicSection hn std) j₀ j₁ ℓ :=
  signedAlgebraicChartEquivariance hn std ℓ
    (fun i r => (signedAlgebraicReduction_bijective hn std ℓ gabber i r).injective)

end Ree.RationalEquationField
