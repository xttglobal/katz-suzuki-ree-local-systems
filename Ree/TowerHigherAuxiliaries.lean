/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerAuxiliaryEquations

@[expose] public section

/-! Higher Ree auxiliary functions. The w5 and w8 definitions below correct
subscripts in the definition list of Eid–Duursma, arXiv v1; the equations
are proved from the tower. `Ree.HigherAuxiliarySourceAudit` records the
discrepancy with their equations (4.9), (4.12) and (5.4). -/

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem lang_pow_h (n : ℕ) (a : K) : lang n (a ^ h n) = lang n a ^ h n := by
  simp only [lang]
  rw [pow_right_comm, h, sub_pow_char_pow]

theorem auxiliary₁_pow_h (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) : auxiliary₁ n x ^ h n = x.R ^ h n * x.R - x.U := by
  have hu : x.U ^ q n = x.U + x.R ^ h n * S := by
    have := hx.2.1; unfold lang at this; linear_combination this
  rw [auxiliary₁, h, sub_pow_char_pow]
  change (x.R ^ (3 * h n) * x.R) ^ h n - (x.U ^ (3 * h n)) ^ h n =
    x.R ^ h n * x.R - x.U
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show (3 * h n) * h n = q n by rw [q_eq]; ring, hu, ← hx.1]
  unfold lang
  ring

theorem auxiliary₂_pow_h (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) : auxiliary₂ n x ^ h n = x.R ^ h n * x.U - x.V := by
  have hu : x.U ^ q n = x.U + x.R ^ h n * S := by
    have := hx.2.1; unfold lang at this; linear_combination this
  have hv : x.V ^ q n = x.V + x.R ^ (2 * h n) * S := by
    have := hx.2.2; unfold lang at this; linear_combination this
  rw [auxiliary₂, h, sub_pow_char_pow]
  change (x.R * x.U ^ (3 * h n)) ^ h n - (x.V ^ (3 * h n)) ^ h n =
    x.R ^ h n * x.U - x.V
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show (3 * h n) * h n = q n by rw [q_eq]; ring, hu, hv]
  rw [show 2 * h n = h n * 2 by omega, pow_mul]
  ring

theorem auxiliary₃_pow_h (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) : auxiliary₃ n x ^ h n = x.R ^ h n * x.V - auxiliary₁ n x := by
  have hv : x.V ^ q n = x.V + x.R ^ (2 * h n) * S := by
    have := hx.2.2; unfold lang at this; linear_combination this
  have ha : auxiliary₁ n x ^ q n = auxiliary₁ n x + x.R ^ (3 * h n) * S := by
    have := auxiliary₁_equation n S x hx; unfold lang at this; linear_combination this
  rw [auxiliary₃, h, sub_pow_char_pow]
  change (x.R * x.V ^ (3 * h n)) ^ h n - (auxiliary₁ n x ^ (3 * h n)) ^ h n =
    x.R ^ h n * x.V - auxiliary₁ n x
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show (3 * h n) * h n = q n by rw [q_eq]; ring, hv, ha]
  rw [show 2 * h n = h n * 2 by omega, show 3 * h n = h n * 3 by omega]
  simp only [pow_mul]
  ring

def auxiliary₄ (n : ℕ) (x : Coordinates K) : K :=
  x.R * auxiliary₂ n x ^ h n - x.U * auxiliary₁ n x ^ h n

def auxiliaryV (n : ℕ) (x : Coordinates K) : K :=
  x.R * auxiliary₃ n x ^ h n - x.V * auxiliary₁ n x ^ h n

def auxiliary₅ (n : ℕ) (x : Coordinates K) : K :=
  x.U * auxiliary₃ n x ^ h n - x.V * auxiliary₂ n x ^ h n

def auxiliary₆ (n : ℕ) (x : Coordinates K) : K :=
  auxiliaryV n x ^ (3 * h n) - auxiliary₂ n x ^ (3 * h n) +
    x.R * auxiliary₄ n x ^ (3 * h n)

def auxiliary₇ (n : ℕ) (x : Coordinates K) : K := auxiliary₂ n x + auxiliaryV n x

def auxiliary₈ (n : ℕ) (x : Coordinates K) : K :=
  auxiliary₅ n x ^ (3 * h n) + x.R * auxiliary₇ n x ^ (3 * h n)

theorem auxiliary₄_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliary₄ n x) = (auxiliary₂ n x - x.R * auxiliary₁ n x) ^ h n * S := by
  rw [auxiliary₄, lang_sub, lang_mul, lang_mul, lang_pow_h, lang_pow_h,
    auxiliary₂_equation n S x hx, auxiliary₁_equation n S x hx, hx.1, hx.2.1]
  simp only [mul_pow, ← pow_mul]
  rw [show (3 * h n) * h n = q n by rw [q_eq]; ring, h, sub_pow_char_pow]
  simp only [mul_pow]
  ring

theorem auxiliaryV_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliaryV n x) = (auxiliary₃ n x - x.R ^ 2 * auxiliary₁ n x) ^ h n * S := by
  rw [auxiliaryV, lang_sub, lang_mul, lang_mul, lang_pow_h, lang_pow_h,
    auxiliary₃_equation n S x hx, auxiliary₁_equation n S x hx, hx.1, hx.2.2]
  simp only [mul_pow, ← pow_mul]
  rw [show (3 * h n) * h n = q n by rw [q_eq]; ring, h, sub_pow_char_pow]
  simp only [mul_pow, ← pow_mul]
  ring

theorem auxiliary_cubic_identity (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    auxiliary₃ n x + x.R ^ 2 * auxiliary₁ n x + x.R * auxiliary₂ n x = x.U ^ 3 := by
  have he := congrArg (fun a : K => a ^ 3) (auxiliary₁_pow_h n S x hx)
  rw [← pow_mul, show h n * 3 = 3 * h n by omega] at he
  rw [show (3 : ℕ) = 3 ^ 1 by decide, sub_pow_char_pow] at he
  simp only [pow_one, mul_pow, ← pow_mul] at he
  rw [show h n * 3 = 3 * h n by omega] at he
  rw [auxiliary₃, auxiliary₂, he]
  unfold auxiliary₁
  ring

theorem auxiliary₅_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliary₅ n x) =
      (x.R * auxiliary₃ n x - x.R ^ 2 * auxiliary₂ n x) ^ h n * S := by
  rw [auxiliary₅, lang_sub, lang_mul, lang_mul, lang_pow_h, lang_pow_h,
    auxiliary₃_equation n S x hx, auxiliary₂_equation n S x hx, hx.2.1, hx.2.2]
  simp only [mul_pow, ← pow_mul]
  rw [show (3 * h n) * h n = q n by rw [q_eq]; ring, h, sub_pow_char_pow]
  simp only [mul_pow, ← pow_mul]
  ring

theorem auxiliary₆_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliary₆ n x) = auxiliary₄ n x ^ (3 * h n) * S := by
  rw [auxiliary₆, lang_add, lang_sub, lang_mul, lang_pow_three_h, lang_pow_three_h,
    lang_pow_three_h, auxiliaryV_equation n S x hx, auxiliary₂_equation n S x hx,
    auxiliary₄_equation n S x hx, hx.1]
  simp only [mul_pow, ← pow_mul]
  rw [show h n * (3 * h n) = q n by rw [q_eq]; ring,
    show (3 * h n) * (3 * h n) = q n * 3 by rw [q_eq]; ring,
    pow_mul x.U (q n) 3, pow_right_comm x.U (q n) 3]
  have hthree : (3 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 3)
  have he : (auxiliary₃ n x - x.R ^ 2 * auxiliary₁ n x) +
      x.R * (auxiliary₂ n x - x.R * auxiliary₁ n x) = x.U ^ 3 := by
    have hc := auxiliary_cubic_identity n S x hx
    linear_combination hc - (x.R ^ 2 * auxiliary₁ n x) * hthree
  have heq : (auxiliary₃ n x - x.R ^ 2 * auxiliary₁ n x) ^ q n +
      x.R ^ q n * (auxiliary₂ n x - x.R * auxiliary₁ n x) ^ q n = (x.U ^ 3) ^ q n := by
    simpa only [q, add_pow_char_pow, mul_pow] using congrArg (fun a : K => a ^ q n) he
  linear_combination S ^ (3 * h n) * heq

theorem auxiliary₇_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliary₇ n x) = (x.R * auxiliary₂ n x - auxiliary₃ n x) ^ h n * S := by
  rw [auxiliary₇, lang_add, auxiliary₂_equation n S x hx, auxiliaryV_equation n S x hx]
  have hthree : (3 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 3)
  have he : x.U ^ 3 + (auxiliary₃ n x - x.R ^ 2 * auxiliary₁ n x) =
      x.R * auxiliary₂ n x - auxiliary₃ n x := by
    have hc := auxiliary_cubic_identity n S x hx
    linear_combination -hc + auxiliary₃ n x * hthree
  have heh := congrArg (fun a : K => a ^ h n) he
  rw [h, add_pow_char_pow] at heh
  change (x.U ^ 3) ^ h n + (auxiliary₃ n x - x.R ^ 2 * auxiliary₁ n x) ^ h n =
    (x.R * auxiliary₂ n x - auxiliary₃ n x) ^ h n at heh
  rw [← pow_mul] at heh
  linear_combination S * heh

theorem auxiliary₈_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    lang n (auxiliary₈ n x) = auxiliary₇ n x ^ (3 * h n) * S := by
  rw [auxiliary₈, lang_add, lang_mul, lang_pow_three_h, lang_pow_three_h,
    auxiliary₅_equation n S x hx, auxiliary₇_equation n S x hx, hx.1]
  simp only [mul_pow, ← pow_mul]
  rw [show h n * (3 * h n) = q n by rw [q_eq]; ring]
  have he : x.R * auxiliary₃ n x - x.R ^ 2 * auxiliary₂ n x =
      -(x.R * (x.R * auxiliary₂ n x - auxiliary₃ n x)) := by ring
  rw [he, (odd_q n).neg_pow, mul_pow]
  ring

end Ree.CoordinateChange
