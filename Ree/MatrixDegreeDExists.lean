/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.DegreeDConstituentIrreducible
public import Ree.MatrixGroupData
public import Ladic.MatrixRepBridgeBasic

@[expose] public noncomputable section

/-! The constructed faithful irreducible degree-D matrix representation.
The final assertion, `matrixGroup_NMREE`, is about this finite group, not
a Fourier sheaf. -/

namespace Ree

open Matrix Module Suzuki

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]

def degreeDConstituentBasis :
    Basis (Fin (D n)) E (DegreeDConstituentV (E := E) n) := by
  letI : Module.Free E (DegreeDConstituentV (E := E) n) :=
    Module.Free.of_divisionRing E (DegreeDConstituentV (E := E) n)
  exact Module.finBasisOfFinrankEq E (DegreeDConstituentV (E := E) n)
    (degreeDConstituent_finrank (E := E) n)

def matrixDegreeDRep : MonodromyRep (ReeMatrixGroup n) E (D n) :=
  Ladic.representationInBasis (V := DegreeDConstituentV (E := E) n)
    (degreeDConstituentBasis (E := E) n)
    (degreeDRepresentation (E := E) n)

theorem matrixDegreeDRep_nontrivial : ∃ g, matrixDegreeDRep (E := E) n g ≠ 1 := by
  unfold matrixDegreeDRep
  obtain ⟨g,hg⟩ := degreeDRepresentation_nontrivial (E := E) n
  exact ⟨g, Ladic.representationInBasis_ne_one (E := E) (G := ReeMatrixGroup n)
    (d := D n) (V := DegreeDConstituentV (E := E) n)
    (degreeDConstituentBasis (E := E) n)
    (degreeDRepresentation (E := E) n) hg⟩

theorem matrixDegreeDRep_injective (hn : 1 ≤ n) :
    Function.Injective (matrixDegreeDRep (E := E) n) := by
  unfold matrixDegreeDRep
  exact Ladic.representationInBasis_injective (E := E) (G := ReeMatrixGroup n)
    (d := D n) (V := DegreeDConstituentV (E := E) n)
    (degreeDConstituentBasis (E := E) n)
    (degreeDRepresentation (E := E) n) (degreeDRepresentation_injective (E := E) n hn)

theorem matrixDegreeDRep_isIrreducible [IsAlgClosed E] (hn : 1 ≤ n) :
    IsIrreducibleMatrixRep (matrixDegreeDRep (E := E) n) := by
  apply Ladic.matrix_irreducible_of_representation
  obtain ⟨g,hg⟩ := matrixDegreeDRep_nontrivial (E := E) n
  have hi := Ladic.matrixRepresentation_injective (matrixDegreeDRep_injective (E := E) n hn)
  have ht : Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n) g ≠ 1 := by
    intro hh
    have he := hi (hh.trans (map_one (Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n))).symm)
    exact hg (by rw [he, map_one])
  exact matrixGroup_degreeD_isIrreducible_algClosed n hn
    (E := E) (V := Fin (D n) → E)
    (Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)) (by simp) ht

theorem matrixGroup_hasDegreeDRep [IsAlgClosed E] (hn : 1 ≤ n) :
    HasDegreeDRep n E (ReeMatrixGroup n) :=
  ⟨matrixDegreeDRep (E := E) n, matrixDegreeDRep_injective n hn,
    matrixDegreeDRep_isIrreducible n hn⟩

omit [Fintype (ReeField n)] in
theorem matrixGroup_hasDegreeDRep_algClosed [IsAlgClosed E] (hn : 1 ≤ n) :
    HasDegreeDRep n E (ReeMatrixGroup n) := by
  letI := Fintype.ofFinite (ReeField n)
  exact matrixGroup_hasDegreeDRep (E := E) n hn

omit [Fintype (ReeField n)] in
theorem matrixGroup_NMREE [IsAlgClosed E] (hn : 1 ≤ n) :
    NMREE n E (ReeMatrixGroup n) (matrixReeGroupData n) :=
  ⟨⟨MulEquiv.refl _⟩, matrixGroup_hasDegreeDRep_algClosed (E := E) n hn⟩

end Ree
