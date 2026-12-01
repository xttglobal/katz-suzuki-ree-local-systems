/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerInvolutionRelations

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

/-- The two complementary auxiliary equations recover the defining curve
equations. This is the elementary argument of Eid–Duursma, Lemma 4.3. -/
theorem isSolution_of_auxiliary_pow_h (n : ℕ) (x : Coordinates K)
    (h1 : auxiliary₁ n x ^ h n = x.R ^ h n * x.R - x.U)
    (h2 : auxiliary₂ n x ^ h n = x.R ^ h n * x.U - x.V) :
    IsSolution n (lang n x.R) x := by
  rw [auxiliary₁, h, sub_pow_char_pow, mul_pow] at h1
  rw [auxiliary₂, h, sub_pow_char_pow, mul_pow] at h2
  change (x.R ^ (3 * h n)) ^ h n * x.R ^ h n - (x.U ^ (3 * h n)) ^ h n =
    x.R ^ h n * x.R - x.U at h1
  change x.R ^ h n * (x.U ^ (3 * h n)) ^ h n - (x.V ^ (3 * h n)) ^ h n =
    x.R ^ h n * x.U - x.V at h2
  simp only [← pow_mul, show (3 * h n) * h n = q n by rw [q_eq]; ring] at h1 h2
  refine ⟨rfl, ?_, ?_⟩
  · unfold lang
    linear_combination -h1
  · unfold lang
    rw [show 2 * h n = h n * 2 by omega, pow_mul]
    linear_combination -h2 - x.R ^ h n * h1

def involutionCoordinates (n : ℕ) (x : Coordinates K) : Coordinates K :=
  ⟨auxiliary₆ n x / auxiliary₈ n x,
    auxiliary₁₀ n x / auxiliary₈ n x, auxiliary₉ n x / auxiliary₈ n x⟩

theorem involutionCoordinates_auxiliary₁ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₁ n (involutionCoordinates n x) = auxiliary₃ n x / auxiliary₈ n x := by
  change (auxiliary₆ n x / auxiliary₈ n x) ^ (3 * h n) *
      (auxiliary₆ n x / auxiliary₈ n x) -
      (auxiliary₁₀ n x / auxiliary₈ n x) ^ (3 * h n) = _
  rw [div_pow, div_pow]
  field_simp [hd]
  linear_combination involution_first_three_h_relation n S x hx

theorem involutionCoordinates_auxiliary₂ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₂ n (involutionCoordinates n x) = -auxiliary₂ n x / auxiliary₈ n x := by
  change (auxiliary₆ n x / auxiliary₈ n x) *
      (auxiliary₁₀ n x / auxiliary₈ n x) ^ (3 * h n) -
      (auxiliary₉ n x / auxiliary₈ n x) ^ (3 * h n) = _
  rw [div_pow, div_pow]
  field_simp [hd]
  linear_combination -involution_second_three_h_relation n S x hx

/-- The source coordinate map preserves the curve wherever its denominator
is nonzero. The w2 transformation has the negative sign. -/
theorem involutionCoordinates_isSolution (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    IsSolution n (lang n (involutionCoordinates n x).R) (involutionCoordinates n x) := by
  apply isSolution_of_auxiliary_pow_h
  · rw [involutionCoordinates_auxiliary₁ n S x hx hd]
    change (auxiliary₃ n x / auxiliary₈ n x) ^ h n =
      (auxiliary₆ n x / auxiliary₈ n x) ^ h n *
        (auxiliary₆ n x / auxiliary₈ n x) - auxiliary₁₀ n x / auxiliary₈ n x
    rw [div_pow, div_pow]
    field_simp [hd]
    linear_combination -involution_first_h_relation n S x hx
  · rw [involutionCoordinates_auxiliary₂ n S x hx hd]
    change (-auxiliary₂ n x / auxiliary₈ n x) ^ h n =
      (auxiliary₆ n x / auxiliary₈ n x) ^ h n *
        (auxiliary₁₀ n x / auxiliary₈ n x) - auxiliary₉ n x / auxiliary₈ n x
    rw [div_pow, div_pow, show (-auxiliary₂ n x) ^ h n = -(auxiliary₂ n x ^ h n)
      from (iterateFrobenius K 3 n).map_neg _]
    field_simp [hd]
    linear_combination involution_second_h_relation n S x hx

end Ree.CoordinateChange
