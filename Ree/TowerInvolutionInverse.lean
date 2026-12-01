/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerInvolutionQuadratics

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem involutionCoordinates_auxiliary₄ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₄ n (involutionCoordinates n x) = auxiliary₅ n x / auxiliary₈ n x := by
  rw [auxiliary₄_quadratic n _ _ (involutionCoordinates_isSolution n S x hx hd)]
  change (auxiliary₁₀ n x / auxiliary₈ n x) ^ 2 -
    (auxiliary₆ n x / auxiliary₈ n x) * (auxiliary₉ n x / auxiliary₈ n x) = _
  field_simp [hd]
  linear_combination (involution_quadratic_relations n S x hx).1

theorem involutionCoordinates_auxiliaryV (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliaryV n (involutionCoordinates n x) = -auxiliaryV n x / auxiliary₈ n x := by
  rw [auxiliaryV_quadratic n _ _ (involutionCoordinates_isSolution n S x hx hd),
    involutionCoordinates_auxiliary₁ n S x hx hd]
  change (auxiliary₁₀ n x / auxiliary₈ n x) * (auxiliary₉ n x / auxiliary₈ n x) -
    (auxiliary₆ n x / auxiliary₈ n x) * (auxiliary₃ n x / auxiliary₈ n x) = _
  field_simp [hd]
  linear_combination (involution_quadratic_relations n S x hx).2.1

theorem involutionCoordinates_auxiliary₅ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₅ n (involutionCoordinates n x) = auxiliary₄ n x / auxiliary₈ n x := by
  rw [auxiliary₅_quadratic n _ _ (involutionCoordinates_isSolution n S x hx hd),
    involutionCoordinates_auxiliary₁ n S x hx hd]
  change (auxiliary₉ n x / auxiliary₈ n x) ^ 2 -
    (auxiliary₁₀ n x / auxiliary₈ n x) * (auxiliary₃ n x / auxiliary₈ n x) = _
  field_simp [hd]
  linear_combination (involution_quadratic_relations n S x hx).2.2.1

theorem involutionCoordinates_auxiliary₇ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₇ n (involutionCoordinates n x) = -auxiliary₇ n x / auxiliary₈ n x := by
  rw [auxiliary₇, involutionCoordinates_auxiliary₂ n S x hx hd,
    involutionCoordinates_auxiliaryV n S x hx hd, auxiliary₇]
  ring

theorem involutionCoordinates_auxiliary₆ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₆ n (involutionCoordinates n x) = x.R / auxiliary₈ n x := by
  rw [auxiliary₆_product n _ _ (involutionCoordinates_isSolution n S x hx hd),
    involutionCoordinates_auxiliary₅ n S x hx hd,
    involutionCoordinates_auxiliary₁ n S x hx hd,
    involutionCoordinates_auxiliary₇ n S x hx hd]
  change (auxiliary₉ n x / auxiliary₈ n x) * (auxiliary₄ n x / auxiliary₈ n x) +
    (auxiliary₃ n x / auxiliary₈ n x) * (-auxiliary₇ n x / auxiliary₈ n x) = _
  field_simp [hd]
  linear_combination (involution_quadratic_relations n S x hx).2.2.2.1

theorem involutionCoordinates_auxiliary₈ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₈ n (involutionCoordinates n x) = 1 / auxiliary₈ n x := by
  rw [auxiliary₈_polynomial n _ _ (involutionCoordinates_isSolution n S x hx hd),
    involutionCoordinates_auxiliary₄ n S x hx hd,
    involutionCoordinates_auxiliary₅ n S x hx hd,
    involutionCoordinates_auxiliary₂ n S x hx hd,
    involutionCoordinates_auxiliary₇ n S x hx hd]
  field_simp [hd]
  linear_combination -auxiliary₈_polynomial n S x hx

theorem involutionCoordinates_auxiliary₉ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₉ n (involutionCoordinates n x) = x.V / auxiliary₈ n x := by
  rw [auxiliary₉_product n _ _ (involutionCoordinates_isSolution n S x hx hd),
    involutionCoordinates_auxiliary₄ n S x hx hd,
    involutionCoordinates_auxiliary₂ n S x hx hd,
    involutionCoordinates_auxiliary₇ n S x hx hd]
  change -(auxiliary₉ n x / auxiliary₈ n x) * (auxiliary₅ n x / auxiliary₈ n x) -
    (auxiliary₁₀ n x / auxiliary₈ n x) *
      (-auxiliary₂ n x / auxiliary₈ n x + -auxiliary₇ n x / auxiliary₈ n x) = _
  field_simp [hd]
  linear_combination (involution_quadratic_relations n S x hx).2.2.2.2.1

theorem involutionCoordinates_auxiliary₁₀ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₁₀ n (involutionCoordinates n x) = x.U / auxiliary₈ n x := by
  rw [auxiliary₁₀_product n _ _ (involutionCoordinates_isSolution n S x hx hd),
    involutionCoordinates_auxiliary₁ n S x hx hd,
    involutionCoordinates_auxiliary₄ n S x hx hd,
    involutionCoordinates_auxiliary₂ n S x hx hd,
    involutionCoordinates_auxiliary₇ n S x hx hd]
  change (auxiliary₃ n x / auxiliary₈ n x) * (auxiliary₅ n x / auxiliary₈ n x) +
    (auxiliary₉ n x / auxiliary₈ n x) *
      (-auxiliary₂ n x / auxiliary₈ n x + -auxiliary₇ n x / auxiliary₈ n x) = _
  field_simp [hd]
  linear_combination (involution_quadratic_relations n S x hx).2.2.2.2.2

theorem involutionCoordinates_involutive (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    involutionCoordinates n (involutionCoordinates n x) = x := by
  change Coordinates.mk
    (auxiliary₆ n (involutionCoordinates n x) / auxiliary₈ n (involutionCoordinates n x))
    (auxiliary₁₀ n (involutionCoordinates n x) / auxiliary₈ n (involutionCoordinates n x))
    (auxiliary₉ n (involutionCoordinates n x) / auxiliary₈ n (involutionCoordinates n x)) = x
  rw [involutionCoordinates_auxiliary₆ n S x hx hd,
    involutionCoordinates_auxiliary₁₀ n S x hx hd,
    involutionCoordinates_auxiliary₉ n S x hx hd,
    involutionCoordinates_auxiliary₈ n S x hx hd]
  simp [div_div, hd]

end Ree.CoordinateChange
