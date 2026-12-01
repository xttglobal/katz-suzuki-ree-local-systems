/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalConstantCurveGroup
public import Ree.RationalMarkedCurveAction

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

/-- The independently chosen extensions agree by their generic maps. -/
theorem curveConstantAutomorphism_restrict (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    curveConstantAutomorphism n (τ.restrictScalars (LaurentTower.Constants n)) =
      curveGaloisAutomorphism n τ := by
  apply Iso.ext
  apply Ladic.hom_eq_of_iso_generic_eq (equationGenericIso n)
  change equationGenericPoint n ≫
    (curveConstantAutomorphism n (τ.restrictScalars (LaurentTower.Constants n))).hom =
      equationGenericPoint n ≫ (curveGaloisAutomorphism n τ).hom
  rw [curveConstantAutomorphism_generic, equationGenericPoint_equivariant]
  rfl

end Ree.RationalEquationField
