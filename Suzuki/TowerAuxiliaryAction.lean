/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.TowerAuxiliary

/-! Exact translation formulas for the auxiliary functions. These identities
will control the numerator of the uniformizer displacement.
-/

namespace Suzuki

variable {K : Type*} [CommRing K] [CharP K 2]

def towerShiftA (n : ℕ) (a b : K) : K := a ^ (2 * h n + 1) + b ^ (2 * h n)

def towerShiftB (n : ℕ) (a b : K) : K := a * b ^ (2 * h n) + towerShiftA n a b ^ (2 * h n)

theorem towerAuxiliaryA_translate (n : ℕ) (R Z a b : K) (ha : a ^ q n = a) :
    towerAuxiliaryA n (R + a) (Z + a ^ h n * R + b) =
      towerAuxiliaryA n R Z + a ^ (2 * h n) * R + towerShiftA n a b := by
  have hp : (a ^ h n) ^ (2 * h n) = a := by
    rw [← pow_mul, show h n * (2 * h n) = q n by rw [q_eq]; ring, ha]
  simp only [towerAuxiliaryA, towerShiftA, add_pow_twice_h, mul_pow, hp, pow_succ]
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem towerAuxiliaryB_translate (n : ℕ) (R Z a b : K) (ha : a ^ q n = a) :
    towerAuxiliaryB n (R + a) (Z + a ^ h n * R + b) =
      towerAuxiliaryB n R Z + a * towerAuxiliaryA n R Z + b ^ (2 * h n) * R + towerShiftB n a b := by
  have hp : (a ^ h n) ^ (2 * h n) = a := by
    rw [← pow_mul, show h n * (2 * h n) = q n by rw [q_eq]; ring, ha]
  have hp' : (a ^ (2 * h n)) ^ (2 * h n) = a ^ 2 := by
    rw [← pow_mul, show 2 * h n * (2 * h n) = q n * 2 by rw [q_eq]; ring, pow_mul, ha]
  unfold towerAuxiliaryB
  rw [towerAuxiliaryA_translate n R Z a b ha]
  simp only [add_pow_twice_h, mul_pow, hp, hp', towerShiftB, towerAuxiliaryA, pow_succ]
  ring_nf
  simp [CharTwo.two_eq_zero]

end Suzuki
