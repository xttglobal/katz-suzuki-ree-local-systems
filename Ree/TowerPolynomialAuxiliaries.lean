/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerFinalAuxiliaries
public import Ree.HigherAuxiliarySourceAudit

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem auxiliary₄_quadratic (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) : auxiliary₄ n x = x.U ^ 2 - x.R * x.V := by
  rw [auxiliary₄, auxiliary₂_pow_h n S x hx, auxiliary₁_pow_h n S x hx]
  ring

theorem auxiliaryV_quadratic (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) : auxiliaryV n x = x.U * x.V - x.R * auxiliary₁ n x := by
  rw [auxiliaryV, auxiliary₃_pow_h n S x hx, auxiliary₁_pow_h n S x hx]
  ring

theorem auxiliary₅_quadratic (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) : auxiliary₅ n x = x.V ^ 2 - x.U * auxiliary₁ n x := by
  rw [auxiliary₅, auxiliary₃_pow_h n S x hx, auxiliary₂_pow_h n S x hx]
  ring

theorem auxiliary₈_pow_h (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₈ n x ^ h n = auxiliary₅ n x + x.R ^ h n * auxiliary₇ n x := by
  have hp (a b : K) : (a + b) ^ h n = a ^ h n + b ^ h n :=
    (iterateFrobenius K 3 n).map_add _ _
  rw [auxiliary₈, hp, mul_pow]
  simp only [← pow_mul]
  rw [show (3 * h n) * h n = q n by rw [q_eq]; ring]
  have h5 := auxiliary₅_equation n S x hx
  have h7 := auxiliary₇_equation n S x hx
  have he : x.R * auxiliary₃ n x - x.R ^ 2 * auxiliary₂ n x =
      -(x.R * (x.R * auxiliary₂ n x - auxiliary₃ n x)) := by ring
  have hn (a : K) : (-a) ^ h n = -(a ^ h n) :=
    (iterateFrobenius K 3 n).map_neg _
  rw [he, hn, mul_pow] at h5
  unfold lang at h5 h7
  linear_combination h5 + x.R ^ h n * h7

theorem auxiliary₆_polynomial (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₆ n x = x.V ^ 3 + auxiliary₁ n x * auxiliary₂ n x -
      x.R * auxiliary₁ n x ^ 2 := by
  have hv : (x.V ^ h n) ^ 3 =
      x.R * ((x.R ^ h n) ^ 3 * x.R - auxiliary₁ n x) - auxiliary₂ n x := by
    rw [← pow_mul, ← pow_mul, show h n * 3 = 3 * h n by omega]
    unfold auxiliary₂ auxiliary₁
    ring
  apply (iterateFrobenius K 3 n).injective
  change auxiliary₆ n x ^ h n = _ ^ h n
  rw [auxiliary₆_pow_h n S x hx]
  simp only [h, add_pow_char_pow, sub_pow_char_pow, mul_pow]
  change x.R ^ h n * auxiliary₄ n x + auxiliary₂ n x + auxiliary₇ n x =
    (x.V ^ 3) ^ h n + auxiliary₁ n x ^ h n * auxiliary₂ n x ^ h n -
      x.R ^ h n * (auxiliary₁ n x ^ 2) ^ h n
  rw [pow_right_comm x.V 3 (h n), pow_right_comm (auxiliary₁ n x) 2 (h n), hv,
    auxiliary₁_pow_h n S x hx, auxiliary₂_pow_h n S x hx,
    auxiliary₄_quadratic n S x hx, auxiliary₇, auxiliaryV_quadratic n S x hx]
  have hthree : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination
    (auxiliary₂ n x + x.R ^ h n * x.U ^ 2 - (x.R ^ h n) ^ 2 * x.R * x.U) * hthree

theorem auxiliary₈_quadratic (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₈ n x = auxiliary₂ n x ^ 2 - x.R * auxiliary₆ n x -
      auxiliary₁ n x * auxiliary₃ n x := by
  apply (iterateFrobenius K 3 n).injective
  change auxiliary₈ n x ^ h n = _ ^ h n
  rw [auxiliary₈_pow_h n S x hx]
  simp only [h, sub_pow_char_pow, mul_pow]
  change auxiliary₅ n x + x.R ^ h n * auxiliary₇ n x =
    (auxiliary₂ n x ^ 2) ^ h n - x.R ^ h n * auxiliary₆ n x ^ h n -
      auxiliary₁ n x ^ h n * auxiliary₃ n x ^ h n
  rw [pow_right_comm (auxiliary₂ n x) 2 (h n), auxiliary₂_pow_h n S x hx,
    auxiliary₆_pow_h n S x hx, auxiliary₁_pow_h n S x hx, auxiliary₃_pow_h n S x hx,
    auxiliary₄_quadratic n S x hx, auxiliary₅_quadratic n S x hx,
    auxiliary₇, auxiliaryV_quadratic n S x hx]
  have hthree : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination
    x.R ^ h n * (auxiliary₂ n x + x.U * x.V - x.R * auxiliary₁ n x) * hthree

theorem auxiliary₈_polynomial (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₈ n x = auxiliary₄ n x * auxiliary₅ n x -
      (auxiliary₂ n x + auxiliary₇ n x) * auxiliary₇ n x := by
  have hc : auxiliary₃ n x = x.U ^ 3 - x.R ^ 2 * auxiliary₁ n x -
      x.R * auxiliary₂ n x := by
    linear_combination auxiliary_cubic_identity n S x hx
  rw [auxiliary₈_quadratic n S x hx, auxiliary₆_polynomial n S x hx, hc,
    auxiliary₄_quadratic n S x hx, auxiliary₅_quadratic n S x hx,
    auxiliary₇, auxiliaryV_quadratic n S x hx]
  have hthree : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination (auxiliary₂ n x ^ 2 +
    (auxiliary₂ n x - x.R * auxiliary₁ n x) *
      (x.U * x.V - x.R * auxiliary₁ n x)) * hthree

end Ree.CoordinateChange
