/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OtherMarkedUpperDifferent
public import Ree.MarkedQuotientSchemeDifferentLength

/-! The full quotient's original scheme differential length is constant
on the entire marked orbit, by its invariant matrix action. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem reeQuotientCurve_differential_length_action (n : ℕ) (g : ReeMatrixGroup n)
    (x : gluedScheme n) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) ((matrixCurveAction n g).hom x) =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x := by
  rw [Ladic.schemeStalkDifferentialLength_precomp_open (matrixCurveAction n g).hom
    (reeQuotientCurve n) x, reeQuotientCurve_invariant]

theorem reeMarkedOrbit_full_scheme_differential_length (n : ℕ) (x : gluedScheme n)
    (hx : x ∈ reeMarkedOrbit n) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x =
      (markedDifferentExponent n : ℕ∞) := by
  obtain ⟨g, rfl⟩ := hx
  rw [reeQuotientCurve_differential_length_action]
  exact reeMarkedQuotient_scheme_differential_length n

end Ree.RationalEquationField
