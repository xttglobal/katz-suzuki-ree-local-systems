/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixIrreducible
public import Ree.CoefficientCharacter

@[expose] public noncomputable section

/-! Lower degree and irreducibility bounds with algebraically closed coefficients. -/

namespace Ree

open Representation Module

variable (n : ℕ) (hn : 1 ≤ n) {E V : Type}
  [Field E] [CharZero E] [IsAlgClosed E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]

include hn

theorem matrixGroup_finrank_ge_D_algClosed
    (ρ : Representation E (ReeMatrixGroup n) V)
    {g : ReeMatrixGroup n} (hg : ρ g ≠ 1) : D n ≤ finrank E V := by
  letI := Fintype.ofFinite (ReeField n)
  exact matrixGroup_finrank_ge_D n hn (coefficientAddChar n E)
    (coefficientAddChar_isPrimitive n E) ρ hg

theorem matrixGroup_degreeD_isIrreducible_algClosed
    (ρ : Representation E (ReeMatrixGroup n) V)
    (hdim : finrank E V = D n) {g : ReeMatrixGroup n} (hg : ρ g ≠ 1) :
    ρ.IsIrreducible := by
  letI := Fintype.ofFinite (ReeField n)
  exact matrixGroup_degreeD_isIrreducible n hn (coefficientAddChar n E)
    (coefficientAddChar_isPrimitive n E) ρ hdim hg

theorem matrixGroup_trivial_of_finrank_lt
    (ρ : Representation E (ReeMatrixGroup n) V) (hdim : finrank E V < D n)
    (g : ReeMatrixGroup n) : ρ g = 1 := by
  by_contra hg
  exact (not_le_of_gt hdim) (matrixGroup_finrank_ge_D_algClosed n hn ρ hg)

end Ree
