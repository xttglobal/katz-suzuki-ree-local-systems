/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.Norm
public import Ladic.RingCharThree

@[expose] public noncomputable section

/-! # Algebraic identities for the Ree norm -/

namespace Ree

private theorem ofNat_eq_zero (n m : ℕ) [m.AtLeastTwo] (hm : 3 ∣ m) :
    no_index (ofNat(m) : ReeField n) = 0 := by
  exact_mod_cast (CharP.cast_eq_zero_iff (ReeField n) 3 m).mpr hm

theorem reeNorm_inverse (n : ℕ) (a b c : ReeField n) :
    reeNorm n (-a) (-b+a*reeTitsTheta n a) (-c) = reeNorm n a b c := by
  simp only [reeNorm, map_neg, map_add, map_mul, reeTitsTheta_twice]
  apply sub_eq_zero.mp
  ring_nf
  simp (disch := norm_num) only [ofNat_eq_zero, mul_zero, neg_zero, add_zero]

theorem reeNorm_scale (n : ℕ) (t a b c : ReeField n) :
    reeNorm n (t*a) (t*reeTitsTheta n t*b) (t^2*reeTitsTheta n t*c) =
      t^4*(reeTitsTheta n t)^2*reeNorm n a b c := by
  simp only [reeNorm, map_mul, map_pow, reeTitsTheta_twice]
  ring

theorem reeNorm_decomposition (n : ℕ) (a b c : ReeField n) :
    reeNorm n a b c = a * reeNormV n a b c + b * reeNormU n a b c + c^2 := by
  have h3 : (3 : ReeField n) = 0 := ofNat_eq_zero n 3 dvd_rfl
  simp only [reeNorm, reeNormV, reeNormU]
  linear_combination -h3 * a^2 * b^2

theorem reeNormU_omega (n : ℕ) (a b c : ReeField n) :
    reeNormU n (-reeNormV n a b c)
      (-reeNormU n a b c * reeTitsTheta n (reeNorm n a b c))
      (-c * reeTitsTheta n (reeNorm n a b c) * reeNorm n a b c) =
    -b * (reeNorm n a b c)^2 * reeTitsTheta n (reeNorm n a b c) := by
  simp only [reeNormU, reeNormV, reeNorm, map_neg, map_sub, map_add, map_mul, map_pow,
    reeTitsTheta_twice]
  ring_char3

theorem reeNormV_omega (n : ℕ) (a b c : ReeField n) :
    reeNormV n (-reeNormV n a b c)
      (-reeNormU n a b c * reeTitsTheta n (reeNorm n a b c))
      (-c * reeTitsTheta n (reeNorm n a b c) * reeNorm n a b c) =
    -a * (reeNorm n a b c)^2 * (reeTitsTheta n (reeNorm n a b c))^2 := by
  simp only [reeNormV, reeNormU, reeNorm, map_neg, map_sub, map_add, map_mul, map_pow,
    reeTitsTheta_twice]
  ring_char3

theorem reeNorm_omega (n : ℕ) (a b c : ReeField n) :
    reeNorm n (-reeNormV n a b c)
      (-reeNormU n a b c * reeTitsTheta n (reeNorm n a b c))
      (-c * reeTitsTheta n (reeNorm n a b c) * reeNorm n a b c) =
    (reeTitsTheta n (reeNorm n a b c))^2 * (reeNorm n a b c)^3 := by
  rw [reeNorm_decomposition, reeNormU_omega, reeNormV_omega]
  calc
    _ = (reeTitsTheta n (reeNorm n a b c))^2 * (reeNorm n a b c)^2 *
        (a * reeNormV n a b c + b * reeNormU n a b c + c^2) := by ring
    _ = _ := by rw [← reeNorm_decomposition]; ring

end Ree
