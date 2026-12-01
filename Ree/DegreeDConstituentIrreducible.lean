/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.DegreeDConstituent
public import Ree.MatrixDegreeBoundsClosed

@[expose] public noncomputable section

namespace Ree

open Representation Module

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]

theorem degreeDRepresentation_isIrreducible [IsAlgClosed E] (hn : 1 ≤ n) :
    Representation.IsIrreducible (k := E) (V := DegreeDConstituentV (E := E) n)
      (degreeDRepresentation n) := by
  obtain ⟨g,hg⟩ := degreeDRepresentation_nontrivial (E := E) n
  exact matrixGroup_degreeD_isIrreducible_algClosed n hn
    (E := E) (V := DegreeDConstituentV (E := E) n)
    (degreeDRepresentation (E := E) n) (degreeDConstituent_finrank (E := E) n) hg

theorem degreeDRepresentation_borel_restriction [IsAlgClosed E] (hn : 1 ≤ n) :
    Nonempty (((borelQuadraticLine (E := E) n).prod
      (borelRepresentation n (coefficientAddChar n E))).Equiv
      ((degreeDRepresentation (E := E) n).comp (matrixGroupBorel n))) :=
  matrixGroup_borel_restriction n hn
    (E := E) (V := DegreeDConstituentV (E := E) n)
    (degreeDRepresentation (E := E) n)
    (degreeDRepresentation_injective (E := E) n hn) (coefficientAddChar n E)
    (coefficientAddChar_isPrimitive n E) (degreeDConstituent_finrank (E := E) n)

end Ree
