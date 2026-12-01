/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixGroup
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public noncomputable section

/-! # The orthogonal form in the concrete KLM convention -/

namespace Ree

open Matrix

def reeGramMatrix (k : Type*) [CommRing k] : Matrix (Fin 7) (Fin 7) k :=
  !![0,0,0,0,0,0,1;
     0,0,0,0,0,1,0;
     0,0,0,0,1,0,0;
     0,0,0,-1,0,0,0;
     0,0,1,0,0,0,0;
     0,1,0,0,0,0,0;
     1,0,0,0,0,0,0]

def reeBilinear (k : Type*) [CommRing k] : LinearMap.BilinForm k (Fin 7 → k) :=
  Matrix.toBilin' (reeGramMatrix k)

def reeQuadric {k : Type*} [CommRing k] (x : Fin 7 → k) : k :=
  x 0*x 6+x 1*x 5+x 2*x 4+(x 3)^2

theorem reeBilinear_apply {k : Type*} [CommRing k] (x y : Fin 7 → k) :
    reeBilinear k x y = x 0*y 6+x 1*y 5+x 2*y 4-x 3*y 3+
      x 4*y 2+x 5*y 1+x 6*y 0 := by
  simp [reeBilinear, Matrix.toBilin'_apply', reeGramMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  ring

theorem reeBilinear_symm {k : Type*} [CommRing k] (x y : Fin 7 → k) :
    reeBilinear k x y = reeBilinear k y x := by
  simp only [reeBilinear_apply]
  ring

theorem reeBilinear_nondegenerate {k : Type*} [CommRing k] (x : Fin 7 → k)
    (hx : ∀ y, reeBilinear k x y = 0) : x = 0 := by
  have hh (i : Fin 7) := hx (Pi.single i 1)
  ext i
  have hi := hh i.rev
  fin_cases i <;> simpa [reeBilinear_apply, Fin.rev] using hi

theorem reeBilinear_self (n : ℕ) (x : Fin 7 → ReeField n) :
    reeBilinear (ReeField n) x x = -reeQuadric x := by
  have h3 : (3 : ReeField n) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ReeField n) 3 3).mpr dvd_rfl
  rw [reeBilinear_apply, reeQuadric]
  linear_combination h3*(x 0*x 6+x 1*x 5+x 2*x 4)

theorem reeQuadric_polar (n : ℕ) (x y : Fin 7 → ReeField n) :
    reeQuadric (x+y) = reeQuadric x+reeQuadric y+reeBilinear (ReeField n) x y := by
  have h3 : (3 : ReeField n) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ReeField n) 3 3).mpr dvd_rfl
  simp only [reeQuadric, reeBilinear_apply, Pi.add_apply]
  linear_combination h3*x 3*y 3

theorem reeGram_mul_preserved {k : Type*} [CommRing k] {A B : Matrix (Fin 7) (Fin 7) k}
    (hA : A.transpose * reeGramMatrix k * A = reeGramMatrix k)
    (hB : B.transpose * reeGramMatrix k * B = reeGramMatrix k) :
    (A*B).transpose * reeGramMatrix k * (A*B) = reeGramMatrix k := by
  rw [Matrix.transpose_mul]
  calc
    _ = B.transpose * (A.transpose * reeGramMatrix k * A) * B := by simp only [mul_assoc]
    _ = _ := by rw [hA,hB]

theorem reeBilinear_preserved_of_gram {k : Type*} [CommRing k]
    {A : Matrix (Fin 7) (Fin 7) k} (hA : A.transpose * reeGramMatrix k * A = reeGramMatrix k)
    (x y : Fin 7 → k) :
    reeBilinear k (A *ᵥ x) (A *ᵥ y) = reeBilinear k x y := by
  simp only [reeBilinear, Matrix.toBilin'_apply']
  rw [← Matrix.vecMul_transpose A x, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec]
  rw [← mul_assoc, hA]

end Ree
