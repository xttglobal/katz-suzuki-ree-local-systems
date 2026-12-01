/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMCoordinates
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! # The positive-root seven-dimensional Ree matrices

These are the matrices x_S(t,u,v) of Kemper–Lübeck–Magaard, pp. 3–4,
written using the h-Frobenius map. Their multiplication is checked here.
-/

namespace Ree

open Matrix

noncomputable def klmMatrix (n : ℕ) (t u v : ReeField n) :
    Matrix (Fin 7) (Fin 7) (ReeField n) :=
  let T := reeTheta n t
  let U := reeTheta n u
  let V := reeTheta n v
  !![1, T, -U, T*U-V, -u-T^3*t-T*V, -v-U*V-T^3*t^2-T*U^2,
       T*v-U*u+T^4*t^2-V^2-T^3*t*U-T*U*V;
     0, 1, t, U+T*t, -T^2*t-V, -U^2+T*t*U+t*V,
       v+t*u-T^2*t*U-U*V-T^3*t^2-T*t*V;
     0, 0, 1, T, -T^2, V+T*U, u+T^3*t-T*V-T^2*U;
     0, 0, 0, 1, T, U, T*U-V;
     0, 0, 0, 0, 1, -t, U+T*t;
     0, 0, 0, 0, 0, 1, -T;
     0, 0, 0, 0, 0, 0, 1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem klmMatrix_mul (n : ℕ) (t u v s a b : ReeField n) :
    klmMatrix n t u v * klmMatrix n s a b =
      klmMatrix n (t+s) (u+a-t*(reeTheta n s)^3)
        (v+b-t^2*(reeTheta n s)^3-s*u+t*(reeTheta n s)^3*s) := by
  have h3 : (3 : ReeField n) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ReeField n) 3 3).mpr dvd_rfl
  have h4 : (4 : ReeField n) = 1 := by linear_combination h3
  have h5 : (5 : ReeField n) = -1 := by linear_combination 2*h3
  have h6 : (6 : ReeField n) = 0 := by linear_combination 2*h3
  have h9 : (9 : ReeField n) = 0 := by linear_combination 3*h3
  have h11 : (11 : ReeField n) = -1 := by linear_combination 4*h3
  have h15 : (15 : ReeField n) = 0 := by linear_combination 5*h3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [klmMatrix, Matrix.mul_apply, Fin.sum_univ_succ, map_add, map_sub, map_mul, map_pow] <;>
    (try ring_nf) <;> simp [h3,h4,h5,h6,h9,h11,h15,two_eq_neg_one,sub_eq_add_neg]

end Ree
