/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalReeMarkedAction

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

theorem fieldInvolution_R (n : ℕ) :
    fieldInvolution n (coordinates n).R = uniformizer n :=
  (congrArg CoordinateChange.Coordinates.R (fieldInvolution_coordinates n)).trans
    (invertedCoordinates_R n)

/-- The involution sends a pole to a uniformizer, whereas quotient
automorphisms preserve the chosen valuation. -/
theorem fieldInvolution_ne_restrict (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    fieldInvolution n ≠ τ.restrictScalars (LaurentTower.Constants n) := by
  intro he
  have hv := automorphism_preserves_valuation n τ (coordinates n).R
  change valuation n (τ (coordinates n).R) = valuation n (coordinates n).R at hv
  have hr := fieldInvolution_R n
  rw [he] at hr
  change τ (coordinates n).R = uniformizer n at hr
  rw [hr] at hv
  have hp : 1 < valuation n (coordinates n).R := (LaurentTower.R_value n).1
  exact (not_lt_of_ge (uniformizer_value_lt_one n).le) (hv ▸ hp)

theorem fieldInvolution_ne_one (n : ℕ) : fieldInvolution n ≠ 1 :=
  fieldInvolution_ne_restrict n 1

theorem fieldInvolution_ne_borel (n : ℕ) (g : CoordinateBorelGroup n) :
    fieldInvolution n ≠ borelConstantHom n g :=
  fieldInvolution_ne_restrict n (borelGaloisEquiv n g)

theorem curveInvolution_ne_refl (n : ℕ) : curveInvolution n ≠ Iso.refl (gluedScheme n) := by
  intro he
  apply fieldInvolution_ne_one n
  apply curveConstantAutomorphism_injective n
  change curveInvolution n = curveConstantAutomorphism n 1
  rw [he]
  apply Iso.ext
  exact (curveConstantAutomorphism_one n).symm

theorem curveInvolution_ne_borel (n : ℕ) (g : CoordinateBorelGroup n) :
    curveInvolution n ≠ borelCurveAction n g := by
  intro he
  apply fieldInvolution_ne_restrict n ((borelGaloisEquiv n g)⁻¹)
  apply curveConstantAutomorphism_injective n
  rw [curveConstantAutomorphism_restrict]
  exact he

end Ree.RationalEquationField
