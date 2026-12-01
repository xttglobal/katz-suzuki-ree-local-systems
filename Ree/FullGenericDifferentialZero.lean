/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossGenericDegree
public import Ladic.SchemeDifferentialLengthAt
public import Mathlib.RingTheory.Unramified.Field

/-! The original full quotient has zero generic differential length. The
full-quotient function-field algebra is installed only locally; the Borel
algebra on the same abstract field types is not substituted. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem reeFullQuotient_generic_differential_length_zero (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (genericPoint (gluedScheme n)) = 0 := by
  rw [Ladic.schemeStalkDifferentialLength_eq_stalkMapAt (reeQuotientCurve n)
    (genericPoint (gluedScheme n)) (genericPoint (gluedBaseScheme n)) (reeQuotientCurve_genericPoint n)]
  letI := reeQuotientFunctionFieldAlgebra n
  letI := reeQuotientFunctionField_galois n
  haveI : Algebra.FormallyUnramified (gluedBaseScheme n).functionField (gluedScheme n).functionField :=
    Algebra.FormallyUnramified.of_isSeparable _ _
  change Module.length (gluedScheme n).functionField
    Ω[(gluedScheme n).functionField⁄(gluedBaseScheme n).functionField] = 0
  exact Module.length_eq_zero

end Ree.RationalEquationField
