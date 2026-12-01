/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossQuotientFinite
public import Ree.RationalMarkedPoint
public import Ree.IntermediateQuotientCurve

/-! The marked quotient image is closed. The intermediate marked fiber below
is defined by the original morphism, without a chart coordinate. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

abbrev ReeMarkedIntermediateFiber (n : ℕ) :=
  {z : gluedBaseScheme n // reeIntermediateCurve n z = reeQuotientCurve n (markedPoint n)}

theorem reeMarkedQuotientPoint_isClosed (n : ℕ) :
    IsClosed ({reeQuotientCurve n (markedPoint n)} : Set (gluedBaseScheme n)) := by
  have h := (reeQuotientCurve n).isClosedMap ({markedPoint n} : Set (gluedScheme n))
    (markedPoint_isClosed n)
  simpa only [Set.image_singleton] using h

end Ree.RationalEquationField
