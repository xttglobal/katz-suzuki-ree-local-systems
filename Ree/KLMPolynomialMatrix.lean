/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMMatrix

@[expose] public section

namespace Ree

variable {K L : Type*} [CommRing K] [CommRing L]

/-- The KLM matrix as a polynomial in its six scalar entries. -/
def klmPolynomialMatrix (t u v T U V : K) : Matrix (Fin 7) (Fin 7) K :=
  !![1, T, -U, T*U-V, -u-T^3*t-T*V, -v-U*V-T^3*t^2-T*U^2,
       T*v-U*u+T^4*t^2-V^2-T^3*t*U-T*U*V;
     0, 1, t, U+T*t, -T^2*t-V, -U^2+T*t*U+t*V,
       v+t*u-T^2*t*U-U*V-T^3*t^2-T*t*V;
     0, 0, 1, T, -T^2, V+T*U, u+T^3*t-T*V-T^2*U;
     0, 0, 0, 1, T, U, T*U-V;
     0, 0, 0, 0, 1, -t, U+T*t;
     0, 0, 0, 0, 0, 1, -T;
     0, 0, 0, 0, 0, 0, 1]

theorem map_klmPolynomialMatrix (f : K →+* L) (t u v T U V : K) :
    (klmPolynomialMatrix t u v T U V).map f =
      klmPolynomialMatrix (f t) (f u) (f v) (f T) (f U) (f V) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [klmPolynomialMatrix, map_add, map_sub, map_neg, map_mul, map_pow]

theorem map_klmMatrix (n : ℕ) (f : ReeField n →+* K) (t u v : ReeField n) :
    (klmMatrix n t u v).map f =
      klmPolynomialMatrix (f t) (f u) (f v)
        (f (reeTheta n t)) (f (reeTheta n u)) (f (reeTheta n v)) :=
  map_klmPolynomialMatrix f t u v (reeTheta n t) (reeTheta n u) (reeTheta n v)

end Ree
