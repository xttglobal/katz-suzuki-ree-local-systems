/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixDegreeDExists
public import Ree.BorelType

@[expose] public noncomputable section

/-! # Borel restriction and character of the constructed degree-D representation

These are statements about the finite Ree group.
-/

namespace Ree

open Representation Module
open scoped Classical

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]

omit [CharZero E] in
theorem degreeDRepresentation_det (hn : 1 ≤ n) (g : ReeMatrixGroup n) :
    LinearMap.det (A := E) (M := DegreeDConstituentV (E := E) n) (degreeDRepresentation (E := E) n g) = 1 :=
  matrixGroup_representation_det n hn
    (E := E) (V := DegreeDConstituentV (E := E) n) (degreeDRepresentation (E := E) n) g

theorem degreeDRepresentation_borel (hn : 1 ≤ n)
    (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive) :
    Nonempty (Representation.Equiv (W := DegreeDConstituentV (E := E) n) (borelDegreeD n ψ)
      ((degreeDRepresentation (E := E) n).comp (matrixGroupBorel n))) :=
by
  unfold borelDegreeD
  exact matrixGroup_borel_restriction n hn
    (E := E) (V := DegreeDConstituentV (E := E) n) (degreeDRepresentation (E := E) n)
    (degreeDRepresentation_injective (E := E) n hn) ψ hψ (degreeDConstituent_finrank (E := E) n)

theorem matrixDegreeDRep_borel (hn : 1 ≤ n)
    (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive) :
    Nonempty ((borelDegreeD n ψ).Equiv
      ((Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)).comp (matrixGroupBorel n))) :=
  matrixGroup_borel_restriction n hn
    (E := E) (V := Fin (D n) → E)
    (Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n))
    (Ladic.matrixRepresentation_injective (matrixDegreeDRep_injective (E := E) n hn))
    ψ hψ (by simp)

omit [CharZero E] in
theorem borelQuadraticLine_character (g : BorelGroup n) :
    (borelQuadraticLine (E := E) n).character g =
      (quadraticChar (ReeField n) (g.right : ReeField n) : E) := by
  have he : borelQuadraticLine (E := E) n g =
      (quadraticChar (ReeField n) (g.right : ReeField n) : E) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    rfl
  simp [Representation.character, he]

omit [CharZero E] in
theorem borelDegreeD_character (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)
    (g : BorelGroup n) :
    (borelDegreeD n ψ).character g =
      (quadraticChar (ReeField n) (g.right : ReeField n) : E) +
        if g.right = 1 ∧ g.left.A = 0 ∧ g.left.B = 0 then
          if g.left.C = 0 then (q n : E) * ((q n : E)-1) else -(q n : E)
        else 0 := by
  change LinearMap.trace E _ (LinearMap.prodMap _ _) = _
  rw [LinearMap.trace_prodMap']
  exact congrArg₂ (· + ·) (borelQuadraticLine_character n g)
    (borelRepresentation_character n ψ hψ g)

theorem degreeDRepresentation_borel_character (hn : 1 ≤ n)
    [IsAlgClosed E] (g : BorelGroup n) :
    Representation.character (V := DegreeDConstituentV (E := E) n) (degreeDRepresentation (E := E) n) (matrixGroupBorel n g) =
      (quadraticChar (ReeField n) (g.right : ReeField n) : E) +
        if g.right = 1 ∧ g.left.A = 0 ∧ g.left.B = 0 then
          if g.left.C = 0 then (q n : E) * ((q n : E)-1) else -(q n : E)
        else 0 := by
  obtain ⟨e⟩ := degreeDRepresentation_borel n hn (coefficientAddChar n E)
    (coefficientAddChar_isPrimitive n E)
  exact (congrFun (Representation.char_iso (W := DegreeDConstituentV (E := E) n) e) g).symm.trans
    (borelDegreeD_character n _ (coefficientAddChar_isPrimitive n E) g)

theorem degreeDRepresentation_central_character (hn : 1 ≤ n) [IsAlgClosed E]
    (c : ReeField n) (hc : c ≠ 0) :
    Representation.character (V := DegreeDConstituentV (E := E) n) (degreeDRepresentation (E := E) n)
      (matrixGroupBorel n (borelWild n (ThreeGroup.central c))) = 1 - (q n : E) := by
  rw [degreeDRepresentation_borel_character n hn]
  simp [borelWild, hc, sub_eq_add_neg]

end Ree
