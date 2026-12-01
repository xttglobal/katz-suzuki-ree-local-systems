/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalBranchNormalizedLaurentError
import Ree.LaurentComparisonEquivariance

/-! Positive Lang corrections and a unique coordinate-matching
equation-field comparison for the branch-zero quotient parameter. The
base is the same original completed Laurent base. -/
noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange
set_option autoImplicit false

def originalBranchNormalizedCompletedComparison {n : ℕ} (hn : 1 ≤ n) :
    LaurentTower.CoordinateComparison n (originalBranchLaurentError hn) :=
  LaurentTower.boundedCoordinateComparison hn (originalBranchLaurentError hn)
    (originalBranchLaurentError_bounded hn)

theorem originalBranchNormalizedCompletedComparison_positive {n : ℕ} (hn : 1 ≤ n) :
    let d := originalBranchNormalizedCompletedComparison hn
    LaurentTower.valuation n (d.unit - 1) < 1 ∧
      Close (LaurentTower.valuation n) d.nearby (LaurentTower.coordinates n) ∧
      IsSolution n (LaurentTower.pole n * d.unit) d.nearby := by
  let d := originalBranchNormalizedCompletedComparison hn
  exact ⟨d.unit_near, d.close, d.solution⟩

theorem originalBranchNormalizedCompletedComparison_quotient {n : ℕ} (hn : 1 ≤ n) :
    let d := originalBranchNormalizedCompletedComparison hn
    (LaurentTower.pole n * d.unit) ^ (q n - 1) =
      -((originalReeOrbitSum n - algebraMap (LaurentTower.Constants n) (embeddedField n)
        (originalOrbitTameValue hn) : embeddedField n) : LaurentTower.Extension n) := by
  let d := originalBranchNormalizedCompletedComparison hn
  have h := d.pole_eq
  rw [originalBranchLaurentError_parameter, map_neg,
    originalBranchLaurentParameter_originalMap] at h
  exact h

theorem originalBranchNormalizedCompletedComparison_unique {n : ℕ} (hn : 1 ≤ n) :
    let d := originalBranchNormalizedCompletedComparison hn
    ∃! e : EquationTower.coordinateField (LaurentTower.Base n) n
        (LaurentTower.quotient n + originalBranchLaurentError hn)
        ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n,
      mapCoordinates e.toRingEquiv.toRingHom
        (LaurentTower.perturbedCoordinates n (originalBranchLaurentError hn)) = d.nearby := by
  let d := originalBranchNormalizedCompletedComparison hn
  exact LaurentTower.corrected_coordinates_equiv_unique hn (originalBranchLaurentError hn)
    d.bounded_error d.unit d.unit_eq d.unit_near d.pole_eq d.nearby d.solution d.close

theorem originalBranchNormalizedCompletedComparison_wild {n : ℕ} (hn : 1 ≤ n)
    (a b c : LaurentTower.FiniteConstants n) :
    let d := originalBranchNormalizedCompletedComparison hn
    mapCoordinates (d.wild a b c).toRingEquiv.toRingHom
      (LaurentTower.perturbedCoordinates n (originalBranchLaurentError hn)) =
      wild n (LaurentTower.perturbedConstants n (originalBranchLaurentError hn) a)
        (LaurentTower.perturbedConstants n (originalBranchLaurentError hn) b)
        (LaurentTower.perturbedConstants n (originalBranchLaurentError hn) c)
        (LaurentTower.perturbedCoordinates n (originalBranchLaurentError hn)) :=
  LaurentTower.CoordinateComparison.wild_coordinates _ a b c

theorem originalBranchNormalizedCompletedComparison_tame {n : ℕ} (hn : 1 ≤ n)
    (η : (LaurentTower.FiniteConstants n)ˣ) :
    let d := originalBranchNormalizedCompletedComparison hn
    mapCoordinates (d.tame η).toRingEquiv.toRingHom
      (LaurentTower.perturbedCoordinates n (originalBranchLaurentError hn)) =
      tame n (LaurentTower.perturbedConstants n (originalBranchLaurentError hn) η.val)
        (LaurentTower.perturbedCoordinates n (originalBranchLaurentError hn)) :=
  LaurentTower.CoordinateComparison.tame_coordinates _ η

end Ree.RationalEquationField
