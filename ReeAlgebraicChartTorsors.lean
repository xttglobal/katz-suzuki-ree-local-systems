/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeAlgebraicChartInjection
import ReeChartSpecialHOne

/-! Every finite cyclic class on the signed proper residue curve is detected
on its ordinary generic chart spectra. Finite étale torsor representability
is the only external cohomological input. -/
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
local notation "k₀" => LaurentTower.Constants n
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "γ" => signedCompletedValuedTower hn std
local notation "hγ" => signedCompletedValuedTower_firstField hn std
attribute [local instance] ground groundVal chartFree chartFinite

theorem signedAlgebraicSpecialFibre_injective (torsors : FiniteHOneTorsorRepresentation ℓ) (i : ChartLabels n) (r : ℕ) :
    Function.Injective (ellAdicFiniteCohomologyPullback (signedAlgebraicSpecialFibre hn std i) ℓ r 1) := by
  letI := reeChartResidue_isReduced n k₀ i
  exact boundedChartSpecial_finiteHOne_injective (signedCompletedGaussReduction hn std)
    (originalReeChosenModels hn v₁ c₀ γ hγ i) torsors r

theorem signedAlgebraicSpecialMap_injective_of_torsors [NeZero (ℓ : k₀)] (torsors : FiniteHOneTorsorRepresentation ℓ) (r : ℕ) :
    Function.Injective (schemeChartRestriction (signedAlgebraicSpecialMap hn std) ℓ r) :=
  signedAlgebraicSpecialMap_injective hn std ℓ r (fun i => signedAlgebraicSpecialFibre_injective hn std ℓ torsors i r)

end Ree.RationalEquationField
