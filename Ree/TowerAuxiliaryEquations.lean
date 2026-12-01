/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerSolutionOrbit

@[expose] public section

/-! The first three Pedersen auxiliary functions, as recorded in Eid–Duursma,
§4.1, equations (4.4)–(4.6). Their Frobenius equations are derived here from
the Ree tower equations, with no degree or ramification hypothesis. -/

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

omit [CharP K 3] in
theorem lang_mul (n : ℕ) (a b : K) :
    lang n (a * b) = a ^ q n * lang n b + b * lang n a := by
  simp only [lang, mul_pow]
  ring

theorem lang_pow_three_h (n : ℕ) (a : K) :
    lang n (a ^ (3 * h n)) = lang n a ^ (3 * h n) := by
  have hd : 3 * h n = 3 ^ (n + 1) := by rw [h, pow_succ]; ac_rfl
  simp only [lang]
  rw [pow_right_comm, hd, sub_pow_char_pow]

def auxiliary₁ (n : ℕ) (x : Coordinates K) : K :=
  x.R ^ (3 * h n) * x.R - x.U ^ (3 * h n)

def auxiliary₂ (n : ℕ) (x : Coordinates K) : K :=
  x.R * x.U ^ (3 * h n) - x.V ^ (3 * h n)

def auxiliary₃ (n : ℕ) (x : Coordinates K) : K :=
  x.R * x.V ^ (3 * h n) - auxiliary₁ n x ^ (3 * h n)

theorem auxiliary₁_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) : lang n (auxiliary₁ n x) = x.R ^ (3 * h n) * S := by
  rw [auxiliary₁, lang_sub, mul_comm (x.R ^ (3 * h n)) x.R, lang_mul,
    lang_pow_three_h, lang_pow_three_h, hx.1, hx.2.1, mul_pow, ← pow_mul]
  rw [show h n * (3 * h n) = q n by rw [q_eq]; ring]
  ring

theorem auxiliary₂_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) : lang n (auxiliary₂ n x) = x.U ^ (3 * h n) * S := by
  rw [auxiliary₂, lang_sub, lang_mul, lang_pow_three_h, lang_pow_three_h,
    hx.1, hx.2.1, hx.2.2]
  simp only [mul_pow, ← pow_mul]
  rw [show h n * (3 * h n) = q n by rw [q_eq]; ring,
    show (2 * h n) * (3 * h n) = q n * 2 by rw [q_eq]; ring, pow_mul]
  ring

theorem auxiliary₃_equation (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) : lang n (auxiliary₃ n x) = x.V ^ (3 * h n) * S := by
  rw [auxiliary₃, lang_sub, lang_mul, lang_pow_three_h, lang_pow_three_h,
    hx.1, hx.2.2, auxiliary₁_equation n S x hx]
  simp only [mul_pow, ← pow_mul]
  rw [show (2 * h n) * (3 * h n) = q n * 2 by rw [q_eq]; ring,
    show (3 * h n) * (3 * h n) = q n * 3 by rw [q_eq]; ring]
  simp only [pow_mul]
  ring

end Ree.CoordinateChange
