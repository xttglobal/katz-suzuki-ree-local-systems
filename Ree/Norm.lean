/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMMatrix

@[expose] public noncomputable section

/-! # The Ree norm in the De Medts–Weiss convention

Their theta squares to Frobenius. It is the cube of our h-Frobenius.
The comparison below relates their norm to the KLM corner entry.
-/

namespace Ree

noncomputable def reeTitsTheta (n : ℕ) : ReeField n →+* ReeField n :=
  (frobenius (ReeField n) 3).comp (reeTheta n)

theorem reeTitsTheta_apply (n : ℕ) (a : ReeField n) :
    reeTitsTheta n a = (reeTheta n a)^3 := rfl

@[simp] theorem reeTitsTheta_twice (n : ℕ) (a : ReeField n) :
    reeTitsTheta n (reeTitsTheta n a) = a^3 := by
  simp [reeTitsTheta_apply, map_pow]

@[simp] theorem reeTitsTheta_reeTheta (n : ℕ) (a : ReeField n) :
    reeTitsTheta n (reeTheta n a) = a := reeTheta_twice_cube n a

noncomputable def reeNorm (n : ℕ) (a b c : ReeField n) : ReeField n :=
  -a * reeTitsTheta n c + a * reeTitsTheta n a * reeTitsTheta n b -
    a^3 * reeTitsTheta n a * b - a^2*b^2 + b*reeTitsTheta n b + c^2 -
    a^4*(reeTitsTheta n a)^2

noncomputable def reeNormU (n : ℕ) (a b c : ReeField n) : ReeField n :=
  a^2*b-a*c+reeTitsTheta n b-a^3*reeTitsTheta n a

noncomputable def reeNormV (n : ℕ) (a b c : ReeField n) : ReeField n :=
  reeTitsTheta n a * reeTitsTheta n b - reeTitsTheta n c + a*b^2+b*c-
    a^3*(reeTitsTheta n a)^2

theorem reeNorm_klm_corner (n : ℕ) (t u v : ReeField n) :
    reeNorm n t (u+t*reeTitsTheta n t) (v-t*u) =
      -reeTitsTheta n (klmMatrix n t u v 0 6) := by
  have h3 : (3 : ReeField n) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ReeField n) 3 3).mpr dvd_rfl
  simp only [reeNorm, map_sub, map_add, map_mul, reeTitsTheta_twice]
  simp [klmMatrix, map_sub, map_add, map_mul, map_pow]
  linear_combination h3 * (t*(reeTitsTheta n t)*(reeTitsTheta n u)
    -t^3*(reeTitsTheta n t)*u-t*u*v)

end Ree
