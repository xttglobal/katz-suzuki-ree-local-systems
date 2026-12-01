/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalInvertedField
public import Ree.RationalSolutionOrbit

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

theorem invertedField_matching_exists (n : ℕ) :
    ∃ e : embeddedField n ≃ₐ[Base n] InvertedField n,
      mapCoordinates e.toRingEquiv.toRingHom (coordinates n) = invertedFieldCoordinates n := by
  let e₀ := invertedFieldEquiv n
  let f := e₀.symm.toRingEquiv.toRingHom
  have hy := mapCoordinates_solution n (invertedFieldPole n) (invertedFieldCoordinates n)
    f (invertedField_solution n)
  have hq : pole n ^ (q n - 1) = f (invertedFieldPole n) ^ (q n - 1) := by
    rw [← map_pow, invertedField_quotient]
    change pole n ^ (q n - 1) =
      e₀.symm (algebraMap (Base n) (InvertedField n) (quotient n))
    rw [e₀.symm.commutes, quotient_equation]
  obtain ⟨σ, hσ⟩ := rational_solution_automorphism_exists n (f (invertedFieldPole n))
    (mapCoordinates f (invertedFieldCoordinates n)) hy hq
  refine ⟨σ.trans e₀, ?_⟩
  change mapCoordinates e₀.toRingEquiv.toRingHom
    (mapCoordinates σ.toRingEquiv.toRingHom (coordinates n)) = invertedFieldCoordinates n
  rw [hσ]
  apply Coordinates.ext <;> exact e₀.apply_symm_apply _

def invertedFieldMatching (n : ℕ) : embeddedField n ≃ₐ[Base n] InvertedField n :=
  (invertedField_matching_exists n).choose

theorem invertedFieldMatching_coordinates (n : ℕ) :
    mapCoordinates (invertedFieldMatching n).toRingEquiv.toRingHom (coordinates n) =
      invertedFieldCoordinates n :=
  (invertedField_matching_exists n).choose_spec

/-- The equation-field automorphism, linear over the geometric constants,
whose coordinate images are the classical involution formulas. -/
def fieldInvolution (n : ℕ) :
    embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n :=
  ((invertedFieldMatching n).restrictScalars (LaurentTower.Constants n)).trans
    (invertedFieldUnderlying n)

theorem fieldInvolution_coordinates (n : ℕ) :
    mapCoordinates (fieldInvolution n).toRingEquiv.toRingHom (coordinates n) =
      invertedCoordinates n :=
  invertedFieldMatching_coordinates n

theorem fieldInvolution_square (n : ℕ) :
    (fieldInvolution n).trans (fieldInvolution n) = AlgEquiv.refl := by
  apply algEquiv_eq_of_coordinates (LaurentTower.Constants n)
    (coordinates n) (coordinates_generate_constants n)
  change mapCoordinates (fieldInvolution n).toRingEquiv.toRingHom
    (mapCoordinates (fieldInvolution n).toRingEquiv.toRingHom (coordinates n)) = coordinates n
  rw [fieldInvolution_coordinates]
  change mapCoordinates (fieldInvolution n).toRingEquiv.toRingHom
    (involutionCoordinates n (coordinates n)) = coordinates n
  rw [mapCoordinates_involution, fieldInvolution_coordinates]
  exact invertedCoordinates_inverse n

theorem fieldInvolution_involutive (n : ℕ) : Function.Involutive (fieldInvolution n) := by
  intro z
  exact congrArg (fun e : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n => e z)
    (fieldInvolution_square n)

end Ree.RationalEquationField
