/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerPolynomialAuxiliaries

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K]

theorem fixed_power_reduce (n : ℕ) (a : K) (ha : a ^ q n = a) (m d : ℕ) :
    a ^ (q n * m + d) = a ^ (m + d) := by
  rw [pow_add, pow_mul, ha, pow_add]

theorem tame_power_weights (n : ℕ) (a : K) (ha : a ^ q n = a) :
    (a ^ (h n + 1)) ^ (3 * h n) = a ^ (3 * h n + 1) ∧
    (a ^ (2 * h n + 1)) ^ (3 * h n) = a ^ (3 * h n + 2) ∧
    (a ^ (3 * h n + 1)) ^ (3 * h n) = a ^ (3 * h n + 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_mul, show (h n + 1) * (3 * h n) = q n * 1 + 3 * h n by rw [q_eq]; ring,
      fixed_power_reduce n a ha]
    congr 1
    omega
  · rw [← pow_mul, show (2 * h n + 1) * (3 * h n) = q n * 2 + 3 * h n by rw [q_eq]; ring,
      fixed_power_reduce n a ha]
    congr 1
    omega
  · rw [← pow_mul, show (3 * h n + 1) * (3 * h n) = q n * 3 + 3 * h n by rw [q_eq]; ring,
      fixed_power_reduce n a ha]
    congr 1
    omega

theorem auxiliary₁_tame (n : ℕ) (a : K) (x : Coordinates K) (ha : a ^ q n = a) :
    auxiliary₁ n (tame n a x) = a ^ (3 * h n + 1) * auxiliary₁ n x := by
  simp only [auxiliary₁, tame, mul_pow]
  rw [(tame_power_weights n a ha).1]
  simp only [pow_succ]
  ring

theorem auxiliary₂_tame (n : ℕ) (a : K) (x : Coordinates K) (ha : a ^ q n = a) :
    auxiliary₂ n (tame n a x) = a ^ (3 * h n + 2) * auxiliary₂ n x := by
  simp only [auxiliary₂, tame, mul_pow]
  rw [(tame_power_weights n a ha).1, (tame_power_weights n a ha).2.1]
  simp only [pow_add]
  ring

theorem auxiliary₃_tame (n : ℕ) (a : K) (x : Coordinates K) (ha : a ^ q n = a) :
    auxiliary₃ n (tame n a x) = a ^ (3 * h n + 3) * auxiliary₃ n x := by
  rw [auxiliary₃, auxiliary₁_tame n a x ha]
  simp only [tame, mul_pow]
  rw [(tame_power_weights n a ha).2.1, (tame_power_weights n a ha).2.2]
  simp only [auxiliary₃, pow_add]
  ring

variable [CharP K 3]

theorem auxiliary₆_tame (n : ℕ) (S a : K) (x : Coordinates K)
    (ha : a ^ q n = a) (hx : IsSolution n S x) :
    auxiliary₆ n (tame n a x) = a ^ (6 * h n + 3) * auxiliary₆ n x := by
  rw [auxiliary₆_polynomial n (a * S) _ (tame_solution n S a x ha hx),
    auxiliary₁_tame n a x ha, auxiliary₂_tame n a x ha, auxiliary₆_polynomial n S x hx]
  simp only [tame, mul_pow]
  ring

theorem auxiliary₈_tame (n : ℕ) (S a : K) (x : Coordinates K)
    (ha : a ^ q n = a) (hx : IsSolution n S x) :
    auxiliary₈ n (tame n a x) = a ^ (6 * h n + 4) * auxiliary₈ n x := by
  rw [auxiliary₈_quadratic n (a * S) _ (tame_solution n S a x ha hx),
    auxiliary₁_tame n a x ha, auxiliary₂_tame n a x ha, auxiliary₃_tame n a x ha,
    auxiliary₆_tame n S a x ha hx, auxiliary₈_quadratic n S x hx]
  simp only [tame, mul_pow]
  ring

end Ree.CoordinateChange
