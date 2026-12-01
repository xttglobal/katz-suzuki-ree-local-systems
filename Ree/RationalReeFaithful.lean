/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalRowIndependence
public import Ladic.ProjectiveRowScalar
public import Ree.MatrixScalarKernel

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange Matrix

theorem matrixFieldAction_eq_one (n : ℕ) (g : ReeMatrixGroup n)
    (hg : matrixFieldAction n g = 1) : g = 1 := by
  let f : ReeField n →+* LaurentTower.Constants n :=
    (algebraMap (ReeField n) (LaurentTower.Constants n)).comp (frobenius (ReeField n) 3)
  let M : Matrix (Fin 7) (Fin 7) (ReeField n) := g.val
  let w := involutionRow n (coordinates n)
  obtain ⟨a, ha, he⟩ := matrixFieldAction_compatible n g
  have he' : ∀ i, Matrix.vecMul w ((M.map f).map
      (algebraMap (LaurentTower.Constants n) (embeddedField n))) i = a⁻¹ * w i := by
    intro i
    have hi := he i
    rw [hg] at hi
    change w i = a * Matrix.vecMul w ((M.map f).map
      (algebraMap (LaurentTower.Constants n) (embeddedField n))) i at hi
    rw [hi, inv_mul_cancel_left₀ ha]
  obtain ⟨b, _, hb⟩ := Ladic.matrix_scalar_of_row_eigenvector w
    (involutionRow_linearIndependent n) (by exact ⟨0, one_ne_zero⟩) (M.map f) a⁻¹ he'
  have hzero : f (M 0 0) = b := by
    simpa only [Matrix.map_apply, Matrix.diagonal_apply_eq] using
      congrArg (fun A : Matrix (Fin 7) (Fin 7) (LaurentTower.Constants n) => A 0 0) hb
  have hm : M = Matrix.diagonal (fun _ => M 0 0) := by
    apply Matrix.map_injective f.injective
    change M.map f = (Matrix.diagonal (fun _ : Fin 7 => M 0 0)).map f
    rw [hb, Matrix.diagonal_map (map_zero f)]
    congr 1
    funext i
    exact hzero.symm
  exact matrixGroup_scalar_eq_one n g (M 0 0) hm

theorem matrixFieldAction_injective (n : ℕ) : Function.Injective (matrixFieldAction n) :=
  (injective_iff_map_eq_one (matrixFieldAction n)).mpr (matrixFieldAction_eq_one n)

theorem matrixCurveAction_injective (n : ℕ) : Function.Injective (matrixCurveAction n) :=
  (constantCurveHom_injective n).comp (matrixFieldAction_injective n)

end Ree.RationalEquationField
