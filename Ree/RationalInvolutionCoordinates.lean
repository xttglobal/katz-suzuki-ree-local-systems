/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalConstantField
public import Ree.TowerInvolutionNaturality

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

theorem auxiliary₈_ne_zero (n : ℕ) : CoordinateChange.auxiliary₈ n (coordinates n) ≠ 0 := by
  intro he
  have he' := congrArg (fun z : embeddedField n => (z : LaurentTower.Extension n)) he
  change LaurentTower.auxiliary₈ n = 0 at he'
  have hv := (LaurentTower.auxiliary₈_value n).1
  rw [he', map_zero] at hv
  exact (not_lt_of_ge zero_le_one) hv

def invertedCoordinates (n : ℕ) : Coordinates (embeddedField n) :=
  involutionCoordinates n (coordinates n)

def invertedPole (n : ℕ) : embeddedField n := lang n (invertedCoordinates n).R

theorem invertedCoordinates_R (n : ℕ) : (invertedCoordinates n).R = uniformizer n := by
  simp only [invertedCoordinates, involutionCoordinates, uniformizer, inv_div]

theorem invertedCoordinates_solution (n : ℕ) :
    IsSolution n (invertedPole n) (invertedCoordinates n) :=
  involutionCoordinates_isSolution n (pole n) (coordinates n) (equations n) (auxiliary₈_ne_zero n)

theorem invertedCoordinates_inverse (n : ℕ) :
    involutionCoordinates n (invertedCoordinates n) = coordinates n :=
  involutionCoordinates_involutive n (pole n) (coordinates n) (equations n) (auxiliary₈_ne_zero n)

theorem invertedCoordinates_generate_constants (n : ℕ) :
    IntermediateField.adjoin (LaurentTower.Constants n)
      ({(invertedCoordinates n).R, (invertedCoordinates n).U,
        (invertedCoordinates n).V} : Set (embeddedField n)) = ⊤ :=
  (adjoin_involutionCoordinates (LaurentTower.Constants n) n (pole n) (coordinates n)
    (equations n) (auxiliary₈_ne_zero n)).trans (coordinates_generate_constants n)

end Ree.RationalEquationField
