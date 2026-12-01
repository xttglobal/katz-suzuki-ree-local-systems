/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatCore

@[expose] public noncomputable section

namespace Ree

theorem klmSigmaMatrix_mul_inverse (n : ℕ) (a b c : ReeField n) :
    klmSigmaMatrix n a b c * klmSigmaInverse n a b c = 1 := by
  simp only [klmSigmaInverse, klmSigmaMatrix]
  rw [klmMatrix_mul, ← klmMatrix_zero n]
  congr 1 <;>
    simp [map_neg, map_sub, map_add, map_mul, map_pow] <;>
    first
    | (ring; done)
    | (apply sub_eq_zero.mp; ring_nf;
        simp (disch := norm_num) only [reeField_ofNat_eq_zero, mul_zero])

theorem klmSigmaGL_inverse (n : ℕ) (a b c : ReeField n) :
    (klmSigmaGL n a b c)⁻¹ =
      klmSigmaGL n (-a) (-b-a*reeTitsTheta n a) (-c+a^2*reeTitsTheta n a-a*b) := by
  have hh : klmSigmaGL n a b c *
      klmSigmaGL n (-a) (-b-a*reeTitsTheta n a) (-c+a^2*reeTitsTheta n a-a*b) = 1 := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_one, klmSigmaGL_val, klmSigmaInverse] using
      klmSigmaMatrix_mul_inverse n a b c
  apply mul_left_cancel (a := klmSigmaGL n a b c)
  rw [mul_inv_cancel, hh]

theorem klmSigmaGL_inv_val (n : ℕ) (a b c : ReeField n) :
    (((klmSigmaGL n a b c)⁻¹ : GL (Fin 7) (ReeField n)) :
      Matrix (Fin 7) (Fin 7) (ReeField n)) =
      klmSigmaInverse n a b c := by
  rw [klmSigmaGL_inverse, klmSigmaGL_val]
  rfl

theorem klmSigmaGL_coordinates (n : ℕ) (p : ThreeGroup n (ReeField n)) :
    klmSigmaGL n (reeTheta n (klmCoordinates n p).1)
      (reeTheta n (klmCoordinates n p).2.1) (reeTheta n (klmCoordinates n p).2.2) =
    klmWildGL n p := by
  simp [klmSigmaGL]

end Ree
