/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixGroup
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public noncomputable section

namespace Ree

open Matrix

theorem klmMatrix_det (n : ℕ) (t u v : ReeField n) :
    (klmMatrix n t u v).det = 1 := by
  have ht : (klmMatrix n t u v).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [klmMatrix]
  rw [det_of_upperTriangular ht]
  simp [Fin.prod_univ_succ, klmMatrix]

theorem klmTorus_det (n : ℕ) (z : (ReeField n)ˣ) :
    (klmTorusGL n z : Matrix (Fin 7) (Fin 7) (ReeField n)).det = 1 := by
  change (Matrix.diagonal (fun i => (klmTorusWeights n z i).val)).det = 1
  simp [det_diagonal, klmTorusWeights, Fin.prod_univ_succ, mul_assoc]

theorem reeWeylMatrix_det (k : Type*) [CommRing k] : (reeWeylMatrix k).det = 1 := by
  let σ : Equiv.Perm (Fin 7) := Equiv.swap 0 6 * Equiv.swap 1 5 * Equiv.swap 2 4
  have hm : reeWeylMatrix k = -(1 : Matrix (Fin 7) (Fin 7) k).submatrix σ id := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reeWeylMatrix, σ, Matrix.submatrix_apply, Matrix.one_apply,
        Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
  rw [hm, det_neg, det_permute, det_one]
  norm_num [σ, map_mul, Equiv.Perm.sign_swap, Fin.ext_iff]

theorem klmBorel_det (n : ℕ) (g : BorelGroup n) :
    (klmBorelGL n g : Matrix (Fin 7) (Fin 7) (ReeField n)).det = 1 := by
  change ((klmWildGL n g.left : Matrix (Fin 7) (Fin 7) (ReeField n)) *
    (klmTameGL n g.right : Matrix (Fin 7) (Fin 7) (ReeField n))).det = 1
  rw [det_mul]
  change (klmMatrix n (klmCoordinates n g.left).1 (klmCoordinates n g.left).2.1
    (klmCoordinates n g.left).2.2).det *
      (klmTorusGL n (thetaUnit n (thetaUnit n g.right)) :
        Matrix (Fin 7) (Fin 7) (ReeField n)).det = 1
  rw [klmMatrix_det, klmTorus_det, one_mul]

theorem matrixGroup_det (n : ℕ) (g : ReeMatrixGroup n) :
    (g.val : Matrix (Fin 7) (Fin 7) (ReeField n)).det = 1 := by
  have h : ReeMatrixGroup n ≤
      (Matrix.GeneralLinearGroup.det : GL (Fin 7) (ReeField n) →* (ReeField n)ˣ).ker := by
    apply (Subgroup.closure_le _).mpr
    rintro x (⟨b, rfl⟩ | rfl)
    · change Matrix.GeneralLinearGroup.det (klmBorelGL n b) = 1
      apply Units.ext
      simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
      exact klmBorel_det n b
    · change Matrix.GeneralLinearGroup.det (reeWeylGL n) = 1
      apply Units.ext
      simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
      exact reeWeylMatrix_det (ReeField n)
  have he : Matrix.GeneralLinearGroup.det g.val = 1 := h g.property
  simpa only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one] using
    congrArg Units.val he

end Ree
