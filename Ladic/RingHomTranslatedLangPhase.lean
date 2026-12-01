/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring

namespace Ladic

theorem ringHomTranslatedLangPhase {A : Type*} [CommRing A]
    (σ : A →+* A) (r u v a s : A) (m : ℕ)
    (hr : σ r - r = s) (hu : σ u - u = r ^ m * s)
    (hv : σ v - v = r ^ (2 * m) * s) (ha : σ a = a)
    (hb : (r + a) ^ m = r ^ m + a ^ m) :
    σ (v + 2 * a ^ m * u + a ^ (2 * m) * r) -
      (v + 2 * a ^ m * u + a ^ (2 * m) * r) = (r + a) ^ (2 * m) * s := by
  have hr' : σ r = r + s := (sub_eq_iff_eq_add.mp hr).trans (add_comm _ _)
  have hu' : σ u = u + r ^ m * s := (sub_eq_iff_eq_add.mp hu).trans (add_comm _ _)
  have hv' : σ v = v + r ^ (2 * m) * s := (sub_eq_iff_eq_add.mp hv).trans (add_comm _ _)
  have pow2 (x : A) : x ^ (2 * m) = (x ^ m) ^ 2 := by
    rw [Nat.mul_comm 2 m, pow_mul]
  simp only [map_add, map_mul, map_pow, map_ofNat, hr', hu', hv', ha, pow2, hb]
  ring

end Ladic
