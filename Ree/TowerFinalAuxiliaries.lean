/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerHigherAuxiliaries

@[expose] public section

/-! The final two Pedersen auxiliary functions, as recorded by
Eid–Duursma and Skabelund. These proofs derive their Frobenius equations
from the original tower. -/

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

def auxiliary₉ (n : ℕ) (x : Coordinates K) : K :=
  auxiliary₄ n x * auxiliary₂ n x ^ h n - x.U * auxiliary₆ n x ^ h n

def auxiliary₁₀ (n : ℕ) (x : Coordinates K) : K :=
  x.V * auxiliary₆ n x ^ h n - auxiliary₃ n x ^ h n * auxiliary₄ n x

theorem auxiliary₉_lang (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliary₉ n x) = auxiliary₂ n x ^ h n * lang n (auxiliary₄ n x) -
      auxiliary₆ n x ^ h n * lang n x.U := by
  rw [auxiliary₉, lang_sub, lang_mul, lang_mul, lang_pow_h, lang_pow_h,
    auxiliary₂_equation n S x hx, auxiliary₆_equation n S x hx]
  simp only [mul_pow, ← pow_mul]
  rw [show (3 * h n) * h n = q n by rw [q_eq]; ring]
  ring

theorem auxiliary₁₀_lang (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliary₁₀ n x) = auxiliary₆ n x ^ h n * lang n x.V -
      auxiliary₃ n x ^ h n * lang n (auxiliary₄ n x) := by
  rw [auxiliary₁₀, mul_comm (auxiliary₃ n x ^ h n) (auxiliary₄ n x),
    lang_sub, lang_mul, lang_mul, lang_pow_h, lang_pow_h,
    auxiliary₆_equation n S x hx, auxiliary₃_equation n S x hx]
  simp only [mul_pow, ← pow_mul]
  rw [show (3 * h n) * h n = q n by rw [q_eq]; ring]
  ring

theorem auxiliary₉_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliary₉ n x) =
      (auxiliary₂ n x ^ 2 - x.R * auxiliary₁ n x * auxiliary₂ n x -
        x.R * auxiliary₆ n x) ^ h n * S := by
  rw [auxiliary₉_lang n S x hx, auxiliary₄_equation n S x hx, hx.2.1]
  simp only [h, sub_pow_char_pow, pow_two, mul_pow]
  ring

theorem auxiliary₁₀_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliary₁₀ n x) =
      (x.R ^ 2 * auxiliary₆ n x -
        auxiliary₃ n x * (auxiliary₂ n x - x.R * auxiliary₁ n x)) ^ h n * S := by
  rw [auxiliary₁₀_lang n S x hx, auxiliary₄_equation n S x hx, hx.2.2]
  rw [show 2 * h n = h n * 2 by omega, pow_mul]
  simp only [h, sub_pow_char_pow, pow_two, mul_pow]
  ring

end Ree.CoordinateChange
