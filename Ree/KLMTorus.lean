/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMMatrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

/-! # The diagonal torus and its action on the wild matrices

The parameter z below gives diagonal weights (z²r,zr,z,1,z⁻¹,(zr)⁻¹,(z²r)⁻¹),
where r=θ(z)³. This avoids negative exponents in the matrix covariance proof.
-/

namespace Ree

open Matrix

noncomputable def thetaUnit (n : ℕ) : (ReeField n)ˣ →* (ReeField n)ˣ :=
  Units.map (reeTheta n).toMonoidHom

@[simp] theorem thetaUnit_val (n : ℕ) (z : (ReeField n)ˣ) :
    (thetaUnit n z : ReeField n) = reeTheta n z := rfl

@[simp] theorem thetaUnit_twice_cube (n : ℕ) (z : (ReeField n)ˣ) :
    (thetaUnit n (thetaUnit n z))^3 = z := by
  apply Units.ext
  simp

noncomputable def klmTorusWeights (n : ℕ) (z : (ReeField n)ˣ) : Fin 7 → (ReeField n)ˣ :=
  let r := (thetaUnit n z)^3
  ![z^2*r, z*r, z, 1, z⁻¹, (z*r)⁻¹, (z^2*r)⁻¹]

set_option maxHeartbeats 800000 in
noncomputable def klmTorusMatrixHom (n : ℕ) :
    (ReeField n)ˣ →* Matrix (Fin 7) (Fin 7) (ReeField n) where
  toFun z := Matrix.diagonal (fun i => (klmTorusWeights n z i : ReeField n))
  map_one' := by
    rw [Matrix.diagonal_eq_one]
    funext i
    fin_cases i <;> simp [klmTorusWeights]
  map_mul' z w := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [klmTorusWeights, mul_pow, mul_assoc, mul_comm, mul_left_comm]

noncomputable def klmTorusGL (n : ℕ) : (ReeField n)ˣ →* GL (Fin 7) (ReeField n) :=
  (klmTorusMatrixHom n).toHomUnits

@[simp] theorem klmTorusGL_val (n : ℕ) (z : (ReeField n)ˣ) :
    (klmTorusGL n z : Matrix (Fin 7) (Fin 7) (ReeField n)) = klmTorusMatrixHom n z := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem klmTorus_covariance (n : ℕ) (z : (ReeField n)ˣ) (t u v : ReeField n) :
    klmTorusMatrixHom n z * klmMatrix n t u v =
      klmMatrix n ((reeTheta n z)^3*t)
        ((z : ReeField n)^3*(reeTheta n z)^3*u)
        ((z : ReeField n)^3*((reeTheta n z)^3)^2*v) * klmTorusMatrixHom n z := by
  have hz : (z : ReeField n) ≠ 0 := z.ne_zero
  have hr : reeTheta n (z : ReeField n) ≠ 0 := (map_ne_zero (reeTheta n)).mpr hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [klmTorusMatrixHom, klmTorusWeights, klmMatrix, Matrix.diagonal_mul,
      Matrix.mul_diagonal, map_mul, map_pow] <;>
    field_simp

end Ree
