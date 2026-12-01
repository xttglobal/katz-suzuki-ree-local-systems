/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.Parameters
import Ladic.NativeFrobeniusTraceScalar
import Mathlib.Tactic

/- The recentering polar term and the negative linear term together have a
literal AS primitive. -/
noncomputable section
namespace Ree
set_option autoImplicit false

theorem e_mul_h_recenter (n : ℕ) :
    e n * h n = (q n - 1) * (h n - 1) + (2 * h n - 1) := by
  have he : (e n : ℤ) + 3 * (h n : ℤ) = (q n : ℤ) + 1 := by exact_mod_cast e_add n
  have hq : (q n : ℤ) = 3 * (h n : ℤ) ^ 2 := by exact_mod_cast q_eq n
  zify [show 1 ≤ q n from q_pos n, show 1 ≤ h n from h_pos n,
    show 1 ≤ 2 * h n by have := h_pos n; omega]
  linear_combination (h n : ℤ) * he + hq

theorem even_h_sub_one (n : ℕ) : Even (h n - 1) := by
  have hh : Odd (h n) := Odd.pow (by decide : Odd (3 : ℕ))
  obtain ⟨j, hj⟩ := hh
  exact ⟨j, by omega⟩

theorem q_mul_h_recenter (n : ℕ) : q n * h n = 3 ^ (3 * n + 1) := by
  rw [q, h, ← pow_add]
  congr 1
  omega

variable {K : Type*} [CommRing K] [CharP K 3]

theorem recenterCluster_pow_q (n : ℕ) (zeta : K)
    (hz : zeta ^ (q n - 1) = -1) : zeta ^ q n = -zeta := by
  have hq : q n - 1 + 1 = q n := by have := q_pos n; omega
  rw [← hq, pow_succ, hz, neg_one_mul]

theorem recenterCluster_pow_e_h (n : ℕ) (zeta : K)
    (hz : zeta ^ (q n - 1) = -1) :
    (zeta ^ e n) ^ h n = zeta ^ (2 * h n - 1) := by
  rw [← pow_mul, e_mul_h_recenter, pow_add, pow_mul, hz,
    (even_h_sub_one n).neg_one_pow, one_mul]

theorem recenterCluster_pow_e_qh (n : ℕ) (zeta : K)
    (hz : zeta ^ (q n - 1) = -1) :
    (zeta ^ e n) ^ (q n * h n) = -zeta ^ (2 * h n - 1) := by
  calc
    _ = ((zeta ^ e n) ^ h n) ^ q n := by rw [Nat.mul_comm (q n) (h n), pow_mul]
    _ = (zeta ^ (2 * h n - 1)) ^ q n := by rw [recenterCluster_pow_e_h n zeta hz]
    _ = (zeta ^ q n) ^ (2 * h n - 1) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := by rw [recenterCluster_pow_q n zeta hz, (odd_two_h_sub_one n).neg_pow]

def recenterPolarASPrimitive (n : ℕ) (zeta r : K) : K :=
  Ladic.nativeFrobeniusTraceScalar (3 * n + 1) (zeta ^ e n * r)

theorem recenterPolarASPrimitive_equation (n : ℕ) (zeta r : K)
    (hz : zeta ^ (q n - 1) = -1) :
    recenterPolarASPrimitive n zeta r ^ 3 - recenterPolarASPrimitive n zeta r =
      -zeta ^ (2 * h n - 1) * r ^ (q n * h n) - zeta ^ e n * r := by
  rw [recenterPolarASPrimitive, Ladic.nativeFrobeniusTraceScalar_equation,
    ← q_mul_h_recenter, mul_pow, recenterCluster_pow_e_qh n zeta hz]

end Ree
