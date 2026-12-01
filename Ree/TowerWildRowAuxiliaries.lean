/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerPolynomialAuxiliaries
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem pow_three_h_add (n : ℕ) (a b : K) :
    (a + b) ^ (3 * h n) = a ^ (3 * h n) + b ^ (3 * h n) := by
  simpa only [iterateFrobenius_def, h, pow_succ, Nat.mul_comm] using
    (iterateFrobenius K 3 (n + 1)).map_add a b

omit [CharP K 3] in
theorem fixed_h_three_h (n : ℕ) (r : K) (hr : r ^ q n = r) :
    (r ^ h n) ^ (3 * h n) = r := by
  rw [← pow_mul, show h n * (3 * h n) = q n by rw [q_eq]; ring, hr]

omit [CharP K 3] in
theorem fixed_three_h_three_h (n : ℕ) (r : K) (hr : r ^ q n = r) :
    (r ^ (3 * h n)) ^ (3 * h n) = r ^ 3 := by
  rw [← pow_mul, show (3 * h n) * (3 * h n) = q n * 3 by rw [q_eq]; ring,
    pow_mul, hr]

theorem wild_U_three_h (n : ℕ) (r u v : K) (x : Coordinates K)
    (hr : r ^ q n = r) :
    (wild n r u v x).U ^ (3 * h n) =
      x.U ^ (3 * h n) + r * x.R ^ (3 * h n) + u ^ (3 * h n) := by
  simp only [wild, pow_three_h_add, mul_pow, fixed_h_three_h n r hr]

theorem wild_V_three_h (n : ℕ) (r u v : K) (x : Coordinates K)
    (hr : r ^ q n = r) :
    (wild n r u v x).V ^ (3 * h n) = x.V ^ (3 * h n) +
      2 * r * x.U ^ (3 * h n) + r ^ 2 * x.R ^ (3 * h n) + v ^ (3 * h n) := by
  have htwo : (2 : K) ^ (3 * h n) = 2 := by
    simpa only [iterateFrobenius_def, h, pow_succ, Nat.mul_comm] using
      map_ofNat (iterateFrobenius K 3 (n + 1)) 2
  have hr2 : (r ^ (2 * h n)) ^ (3 * h n) = r ^ 2 := by
    rw [← pow_mul,
      show (2 * h n) * (3 * h n) = q n * 2 by rw [q_eq]; ring,
      pow_mul, hr]
  simp only [wild, pow_three_h_add, mul_pow, htwo, fixed_h_three_h n r hr, hr2]

theorem auxiliary₁_wild (n : ℕ) (r u v : K) (x : Coordinates K)
    (hr : r ^ q n = r) :
    auxiliary₁ n (wild n r u v x) = auxiliary₁ n x + r ^ (3 * h n) * x.R +
      auxiliary₁ n (Coordinates.mk r u v) := by
  rw [auxiliary₁, wild_U_three_h n r u v x hr]
  change (x.R + r) ^ (3 * h n) * (x.R + r) - _ = _
  rw [pow_three_h_add]
  simp only [auxiliary₁]
  ring

theorem auxiliary₂_wild (n : ℕ) (r u v : K) (x : Coordinates K)
    (hr : r ^ q n = r) :
    auxiliary₂ n (wild n r u v x) = auxiliary₂ n x + r * auxiliary₁ n x +
      u ^ (3 * h n) * x.R + auxiliary₂ n (Coordinates.mk r u v) := by
  rw [auxiliary₂, wild_U_three_h n r u v x hr, wild_V_three_h n r u v x hr]
  change (x.R + r) * _ - _ = _
  simp only [auxiliary₂, auxiliary₁]
  ring

theorem auxiliary₃_wild (n : ℕ) (r u v : K) (x : Coordinates K)
    (hr : r ^ q n = r) :
    auxiliary₃ n (wild n r u v x) = auxiliary₃ n x - r * auxiliary₂ n x +
      r ^ 2 * auxiliary₁ n x + v ^ (3 * h n) * x.R +
      auxiliary₃ n (Coordinates.mk r u v) := by
  rw [auxiliary₃, wild_V_three_h n r u v x hr, auxiliary₁_wild n r u v x hr]
  simp only [pow_three_h_add, mul_pow, fixed_three_h_three_h n r hr]
  change (x.R + r) * _ - _ = _
  simp only [auxiliary₃, auxiliary₂, auxiliary₁]
  ring_nf <;> reduce_mod_char! <;> ring

end Ree.CoordinateChange
