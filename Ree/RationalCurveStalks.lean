/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalDimension
public import Ladic.SchemeCurveStalks

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open AlgebraicGeometry TopologicalSpace

theorem gluedScheme_nongeneric_discrete (n : ℕ) (x : gluedScheme n)
    (hx : x ≠ genericPoint (gluedScheme n)) :
    IsDiscreteValuationRing ((gluedScheme n).presheaf.stalk x) := by
  letI := gluedScheme_regular_stalk n x
  exact Ladic.discreteStalk_of_regular_of_ne_generic (gluedScheme_dimension_le_one n) x hx

theorem gluedBaseScheme_nongeneric_discrete (n : ℕ) (x : gluedBaseScheme n)
    (hx : x ≠ genericPoint (gluedBaseScheme n)) :
    IsDiscreteValuationRing ((gluedBaseScheme n).presheaf.stalk x) := by
  letI := gluedBaseScheme_regular_stalk n x
  exact Ladic.discreteStalk_of_regular_of_ne_generic (gluedBaseScheme_dimension_le_one n) x hx

instance gluedScheme_stalk_valuationRing (n : ℕ) (x : gluedScheme n) :
    ValuationRing ((gluedScheme n).presheaf.stalk x) :=
  Ladic.valuationStalk_of_regular_curve (gluedScheme_dimension_le_one n)
    (gluedScheme_regular_stalk n) x

instance gluedBaseScheme_stalk_valuationRing (n : ℕ) (x : gluedBaseScheme n) :
    ValuationRing ((gluedBaseScheme n).presheaf.stalk x) :=
  Ladic.valuationStalk_of_regular_curve (gluedBaseScheme_dimension_le_one n)
    (gluedBaseScheme_regular_stalk n) x

end Ree.RationalEquationField
