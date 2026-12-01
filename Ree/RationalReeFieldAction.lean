/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalReeCompatibility

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

/-- An action of the concrete Ree matrix group on the equation field. All
matrix relations follow from row rigidity; faithfulness is separate. -/
def matrixFieldAction (n : ℕ) : ReeMatrixGroup n →*
    (embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) :=
  Ladic.rowAction (matrixCoefficientHom n) (involutionRow n (coordinates n))
    (matrixCoefficientHom_fixed n) (equationRow_rigid n)
    (ReeMatrixGroup n) (reeMatrices_compatible n)

theorem matrixFieldAction_compatible (n : ℕ) (g : ReeMatrixGroup n) :
    Ladic.RowCompatible (matrixCoefficientHom n) (involutionRow n (coordinates n))
      g.val (matrixFieldAction n g) :=
  Ladic.rowAction_compatible (matrixCoefficientHom n) (involutionRow n (coordinates n))
    (matrixCoefficientHom_fixed n) (equationRow_rigid n)
    (ReeMatrixGroup n) (reeMatrices_compatible n) g

theorem matrixFieldAction_borel (n : ℕ) (g : BorelGroup n) :
    matrixFieldAction n (matrixGroupBorel n g) = borelConstantHom n g :=
  Ladic.rowAction_eq (matrixCoefficientHom n) (involutionRow n (coordinates n))
    (matrixCoefficientHom_fixed n) (equationRow_rigid n)
    (ReeMatrixGroup n) (reeMatrices_compatible n) (matrixGroupBorel n g)
    (borelConstantHom n g) (borel_row_compatible n g)

theorem matrixFieldAction_weyl (n : ℕ) :
    matrixFieldAction n ⟨reeWeylGL n, reeWeyl_mem n⟩ = fieldInvolution n :=
  Ladic.rowAction_eq (matrixCoefficientHom n) (involutionRow n (coordinates n))
    (matrixCoefficientHom_fixed n) (equationRow_rigid n)
    (ReeMatrixGroup n) (reeMatrices_compatible n) ⟨reeWeylGL n, reeWeyl_mem n⟩
    (fieldInvolution n) (weyl_row_compatible n)

theorem matrixFieldAction_borel_injective (n : ℕ) :
    Function.Injective (fun g : BorelGroup n => matrixFieldAction n (matrixGroupBorel n g)) := by
  intro g h he
  change matrixFieldAction n (matrixGroupBorel n g) = matrixFieldAction n (matrixGroupBorel n h) at he
  rw [matrixFieldAction_borel, matrixFieldAction_borel] at he
  apply (borelGaloisEquiv n).injective
  apply AlgEquiv.restrictScalars_injective (LaurentTower.Constants n)
  exact he

end Ree.RationalEquationField
