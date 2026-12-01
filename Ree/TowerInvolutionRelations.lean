/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerPolynomialAuxiliaries

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem auxiliary₆_product (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₆ n x = x.V * auxiliary₅ n x + auxiliary₁ n x * auxiliary₇ n x := by
  rw [auxiliary₆_polynomial n S x hx, auxiliary₅_quadratic n S x hx,
    auxiliary₇, auxiliaryV_quadratic n S x hx]
  ring

theorem auxiliary₉_product (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₉ n x = -x.V * auxiliary₄ n x -
      x.U * (auxiliary₂ n x + auxiliary₇ n x) := by
  rw [auxiliary₉, auxiliary₂_pow_h n S x hx, auxiliary₆_pow_h n S x hx]
  ring

theorem auxiliary₁₀_product (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₁₀ n x = auxiliary₁ n x * auxiliary₄ n x +
      x.V * (auxiliary₂ n x + auxiliary₇ n x) := by
  rw [auxiliary₁₀, auxiliary₃_pow_h n S x hx, auxiliary₆_pow_h n S x hx]
  ring

theorem involution_first_h_relation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₆ n x ^ h n * auxiliary₆ n x -
      auxiliary₈ n x ^ h n * auxiliary₁₀ n x -
      auxiliary₃ n x ^ h n * auxiliary₈ n x = 0 := by
  rw [auxiliary₆_pow_h n S x hx, auxiliary₈_pow_h n S x hx,
    auxiliary₃_pow_h n S x hx, auxiliary₆_product n S x hx,
    auxiliary₁₀_product n S x hx, auxiliary₈_polynomial n S x hx]
  ring

theorem involution_second_h_relation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₈ n x ^ h n * auxiliary₉ n x -
      auxiliary₂ n x ^ h n * auxiliary₈ n x -
      auxiliary₆ n x ^ h n * auxiliary₁₀ n x = 0 := by
  rw [auxiliary₈_pow_h n S x hx, auxiliary₂_pow_h n S x hx,
    auxiliary₆_pow_h n S x hx, auxiliary₉_product n S x hx,
    auxiliary₁₀_product n S x hx, auxiliary₈_polynomial n S x hx,
    auxiliary₄_quadratic n S x hx, auxiliary₅_quadratic n S x hx,
    auxiliary₇, auxiliaryV_quadratic n S x hx]
  have hthree : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination -x.V * (auxiliary₂ n x + x.U * x.V - x.R * auxiliary₁ n x) *
    (x.R ^ h n * (x.U ^ 2 - x.R * x.V) + auxiliary₂ n x +
      (auxiliary₂ n x + x.U * x.V - x.R * auxiliary₁ n x)) * hthree

theorem involution_first_cancellation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₄ n x * auxiliary₆ n x - auxiliary₇ n x * auxiliary₁₀ n x -
      x.V * auxiliary₈ n x = 0 := by
  rw [auxiliary₆_product n S x hx, auxiliary₁₀_product n S x hx,
    auxiliary₈_polynomial n S x hx]
  ring

theorem involution_second_cancellation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₇ n x * auxiliary₉ n x - x.U * auxiliary₈ n x -
      auxiliary₄ n x * auxiliary₁₀ n x = 0 := by
  rw [auxiliary₉_product n S x hx, auxiliary₁₀_product n S x hx,
    auxiliary₈_polynomial n S x hx, auxiliary₄_quadratic n S x hx,
    auxiliary₅_quadratic n S x hx, auxiliary₇, auxiliaryV_quadratic n S x hx]
  have hthree : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination -x.V * (x.U ^ 2 - x.R * x.V) *
    (auxiliary₂ n x + x.U * x.V - x.R * auxiliary₁ n x) * hthree

/-- A Frobenius relation and its cancellation identity give the complementary
relation without expanding any auxiliary function. -/
theorem complementary_frobenius_relation (n : ℕ) (S a b c A B C u v w : K)
    (ha : lang n a = A ^ (3 * h n) * S)
    (hb : lang n b = B ^ (3 * h n) * S)
    (hc : lang n c = C ^ (3 * h n) * S)
    (he : a ^ h n * u - b ^ h n * v - c ^ h n * w = 0)
    (hz : A * u - B * v - C * w = 0) :
    a * u ^ (3 * h n) - b * v ^ (3 * h n) - c * w ^ (3 * h n) = 0 := by
  have hs (r s : K) : (r - s) ^ (3 * h n) = r ^ (3 * h n) - s ^ (3 * h n) := by
    rw [show 3 * h n = 3 ^ (n + 1) by rw [h, pow_succ]; ac_rfl,
      sub_pow_char_pow]
  have hpos : 3 * h n ≠ 0 := by simp [h]
  have he' := congrArg (fun z : K => z ^ (3 * h n)) he
  have hz' := congrArg (fun z : K => z ^ (3 * h n)) hz
  simp only [hs, mul_pow, zero_pow hpos] at he' hz'
  simp only [← pow_mul, show h n * (3 * h n) = q n by rw [q_eq]; ring] at he'
  have ha' : a ^ q n = a + A ^ (3 * h n) * S := by unfold lang at ha; linear_combination ha
  have hb' : b ^ q n = b + B ^ (3 * h n) * S := by unfold lang at hb; linear_combination hb
  have hc' : c ^ q n = c + C ^ (3 * h n) * S := by unfold lang at hc; linear_combination hc
  rw [ha', hb', hc'] at he'
  linear_combination he' - S * hz'

theorem involution_first_three_h_relation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₆ n x * auxiliary₆ n x ^ (3 * h n) -
      auxiliary₈ n x * auxiliary₁₀ n x ^ (3 * h n) -
      auxiliary₃ n x * auxiliary₈ n x ^ (3 * h n) = 0 :=
  complementary_frobenius_relation n S _ _ _ _ _ _ _ _ _
    (auxiliary₆_equation n S x hx) (auxiliary₈_equation n S x hx)
    (auxiliary₃_equation n S x hx) (involution_first_h_relation n S x hx)
    (involution_first_cancellation n S x hx)

theorem involution_second_three_h_relation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₈ n x * auxiliary₉ n x ^ (3 * h n) -
      auxiliary₂ n x * auxiliary₈ n x ^ (3 * h n) -
      auxiliary₆ n x * auxiliary₁₀ n x ^ (3 * h n) = 0 :=
  complementary_frobenius_relation n S _ _ _ _ _ _ _ _ _
    (auxiliary₈_equation n S x hx) (auxiliary₂_equation n S x hx)
    (auxiliary₆_equation n S x hx) (involution_second_h_relation n S x hx)
    (involution_second_cancellation n S x hx)

end Ree.CoordinateChange
