/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalRowRigidity

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange Matrix

def borelConstantHom (n : ℕ) : CoordinateBorelGroup n →*
    (embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) :=
  (AlgEquiv.restrictScalarsHom (LaurentTower.Constants n)).comp
    (borelGaloisEquiv n).toMonoidHom

theorem borel_row_compatible (n : ℕ) (g : CoordinateBorelGroup n) :
    Ladic.RowCompatible (matrixCoefficientHom n) (involutionRow n (coordinates n))
      (klmBorelGL n g) (borelConstantHom n g) := by
  obtain ⟨a, ha, he⟩ := borelGalois_row_projective n g
  refine ⟨a, ha, ?_⟩
  intro i
  exact congrFun he i

theorem weyl_row_compatible (n : ℕ) :
    Ladic.RowCompatible (matrixCoefficientHom n) (involutionRow n (coordinates n))
      (reeWeylGL n) (fieldInvolution n) := by
  refine ⟨(auxiliary₈ n (coordinates n))⁻¹, inv_ne_zero (auxiliary₈_ne_zero n), ?_⟩
  intro i
  rw [matrixCoefficientHom_weyl]
  exact congrFun (fieldInvolution_row n) i

theorem reeMatrices_compatible (n : ℕ) :
    ReeMatrixGroup n ≤ Ladic.compatibleMatrices (matrixCoefficientHom n)
      (involutionRow n (coordinates n)) (matrixCoefficientHom_fixed n) := by
  apply (Subgroup.closure_le _).mpr
  rintro g (⟨b, rfl⟩ | rfl)
  · exact ⟨borelConstantHom n b, borel_row_compatible n b⟩
  · exact ⟨fieldInvolution n, weyl_row_compatible n⟩

end Ree.RationalEquationField
