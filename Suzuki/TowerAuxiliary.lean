/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.Tower

/-! Auxiliary functions on the Suzuki tower. Their additive equations
exhibit consecutive pole orders in the local extension.
-/

namespace Suzuki

variable {K : Type*} [CommRing K] [CharP K 2]

theorem add_pow_twice_h (n : ℕ) (x y : K) :
    (x + y) ^ (2 * h n) = x ^ (2 * h n) + y ^ (2 * h n) := by
  simp only [mul_comm 2 (h n), pow_mul, add_pow_h, CharTwo.add_sq]

def towerAuxiliaryA (n : ℕ) (R Z : K) : K := R ^ (2 * h n + 1) + Z ^ (2 * h n)

def towerAuxiliaryB (n : ℕ) (R Z : K) : K := R * Z ^ (2 * h n) + towerAuxiliaryA n R Z ^ (2 * h n)

theorem towerAuxiliaryA_equation (n : ℕ) (R Z s : K)
    (hR : R ^ q n + R = s) (hZ : Z ^ q n + Z = R ^ h n * s) :
    towerAuxiliaryA n R Z ^ q n + towerAuxiliaryA n R Z = R ^ (2 * h n) * s := by
  have hp : (R ^ h n) ^ (2 * h n) = R ^ q n := by
    rw [← pow_mul, q_eq]
    congr 1
    ring
  calc
    _ = (R ^ q n) ^ (2 * h n + 1) + R ^ (2 * h n + 1) +
        (Z ^ q n + Z) ^ (2 * h n) := by
      simp only [towerAuxiliaryA, add_pow_q, add_pow_twice_h]
      rw [pow_right_comm R, pow_right_comm Z]
      ring
    _ = (R ^ q n) ^ (2 * h n + 1) + R ^ (2 * h n + 1) +
        R ^ q n * (R ^ q n + R) ^ (2 * h n) := by rw [hZ, mul_pow, hp, hR]
    _ = R ^ (2 * h n) * (R ^ q n + R) := by
      rw [add_pow_twice_h, pow_succ, pow_succ]
      ring_nf
      simp [CharTwo.two_eq_zero]
    _ = _ := by rw [hR]

theorem towerAuxiliaryB_equation (n : ℕ) (R Z s : K)
    (hR : R ^ q n + R = s) (hZ : Z ^ q n + Z = R ^ h n * s) :
    towerAuxiliaryB n R Z ^ q n + towerAuxiliaryB n R Z = Z ^ (2 * h n) * s := by
  have hp : (R ^ h n) ^ (2 * h n) = R ^ q n := by
    rw [← pow_mul, q_eq]
    congr 1
    ring
  have hp' : (R ^ (2 * h n)) ^ (2 * h n) = (R ^ q n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, q_eq]
    congr 1
    ring
  have hz : Z ^ q n = Z + R ^ h n * s := by
    rw [← hZ, add_comm (Z ^ q n) Z, CharTwo.add_cancel_left]
  calc
    _ = R ^ q n * (Z ^ q n) ^ (2 * h n) + R * Z ^ (2 * h n) +
        (towerAuxiliaryA n R Z ^ q n + towerAuxiliaryA n R Z) ^ (2 * h n) := by
      simp only [towerAuxiliaryB, add_pow_q, mul_pow, add_pow_twice_h]
      rw [pow_right_comm Z, pow_right_comm (towerAuxiliaryA n R Z)]
      ring
    _ = R ^ q n * (Z ^ (2 * h n) + R ^ q n * s ^ (2 * h n)) +
        R * Z ^ (2 * h n) + (R ^ q n) ^ 2 * s ^ (2 * h n) := by
      rw [towerAuxiliaryA_equation n R Z s hR hZ, hz, add_pow_twice_h, mul_pow, mul_pow, hp, hp']
    _ = Z ^ (2 * h n) * (R ^ q n + R) := by
      ring_nf
      simp [CharTwo.two_eq_zero]
    _ = _ := by rw [hR]

end Suzuki
