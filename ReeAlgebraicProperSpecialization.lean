/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeAlgebraicChartTorsors
import ReeAlgebraicChartGabber

/-! The ordinary finite-coefficient chart criterion for the proper signed
curve. The remaining geometric input asks a generic proper class to realize
the restrictions of each proper residue class in the ordinary cohomology
of all the generic chart spectra. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "k₀" => LaurentTower.Constants n
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "P₁" => InfinityChart.gluedCurve n (sv : L₁) (sv).ne_zero
local notation "U" => signedAlgebraicChart hn std
local notation "S₀" => signedAlgebraicSpecialMap hn std
local notation "S₁" => signedAlgebraicGenericMap hn std
local notation "f₀" => schemeChartRestriction S₀ ℓ
local notation "f₁" => schemeChartRestriction S₁ ℓ

def SignedAlgebraicChartImage : Prop := ∀ r x, ∃ y, f₁ r y = f₀ r x

theorem signedProperOfAlgebraicChartImage [NeZero (ℓ : k₀)] [NeZero (ℓ : L₁)]
    (rank : OnePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ]) [∀ r, Finite (ellAdicFiniteHOne P₁ ℓ r)]
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (image : SignedAlgebraicChartImage hn std ℓ) : SignedProperRationalSpecialization hn std ℓ := by
  apply signedProperOfFiniteCharts hn std ℓ rank (schemeChartLevel U ℓ) f₀ f₁
    (schemeChartStep U ℓ) (schemeChartRestriction_step S₀ ℓ) (schemeChartRestriction_step S₁ ℓ)
    (signedAlgebraicSpecialMap_injective_of_torsors hn std ℓ torsors) image
  exact signedAlgebraicChartEquivariance_of_gabber hn std ℓ gabber

end Ree.RationalEquationField
