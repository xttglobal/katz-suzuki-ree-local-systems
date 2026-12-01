/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.TowerInvolutionRelations

/-! The Weyl denominator has no zero away from the zero fibre of the Ree
parameter. This is a coordinate-algebra statement over every
characteristic-three field; it does not use curve stalk factories. -/
noncomputable section
namespace Ree.CoordinateChange
set_option autoImplicit false
variable {K : Type*} [Field K] [CharP K 3]

theorem auxiliary₈_ne_zero_of_parameter_ne_zero (n : ℕ) (S : K)
    (x : Coordinates K) (hx : IsSolution n S x) (hS : S ≠ 0) :
    auxiliary₈ n x ≠ 0 := by
  intro h8
  have h3h : 3 * h n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (h_pos n))
  have h7p : auxiliary₇ n x ^ (3 * h n) * S = 0 := by
    rw [← auxiliary₈_equation n S x hx, h8]
    simp [lang, Nat.ne_of_gt (q_pos n)]
  have h7 : auxiliary₇ n x = 0 :=
    (pow_eq_zero_iff h3h).mp ((mul_eq_zero.mp h7p).resolve_right hS)
  have h5 : auxiliary₅ n x = 0 := by
    have he := auxiliary₈_pow_h n S x hx
    simp only [h8, h7, zero_pow (Nat.ne_of_gt (h_pos n)), mul_zero, add_zero] at he
    exact he.symm
  have h6 : auxiliary₆ n x = 0 := by
    rw [auxiliary₆_product n S x hx, h5, h7]
    ring
  have h4p : auxiliary₄ n x ^ (3 * h n) * S = 0 := by
    rw [← auxiliary₆_equation n S x hx, h6]
    simp [lang, Nat.ne_of_gt (q_pos n)]
  have h4 : auxiliary₄ n x = 0 :=
    (pow_eq_zero_iff h3h).mp ((mul_eq_zero.mp h4p).resolve_right hS)
  have h2p : (auxiliary₂ n x - x.R * auxiliary₁ n x) ^ h n * S = 0 := by
    rw [← auxiliary₄_equation n S x hx, h4]
    simp [lang, Nat.ne_of_gt (q_pos n)]
  have h2 : auxiliary₂ n x = x.R * auxiliary₁ n x :=
    sub_eq_zero.mp ((pow_eq_zero_iff (Nat.ne_of_gt (h_pos n))).mp
      ((mul_eq_zero.mp h2p).resolve_right hS))
  have hUV : x.U * x.V = 0 := by
    have he := h7
    rw [auxiliary₇, auxiliaryV_quadratic n S x hx, h2] at he
    linear_combination he
  have hU : x.U = 0 := by
    rcases mul_eq_zero.mp hUV with hu | hv
    · exact hu
    · have he := h4
      rw [auxiliary₄_quadratic n S x hx, hv] at he
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (by simpa using he)
  have hV : x.V = 0 := by
    have he := h5
    rw [auxiliary₅_quadratic n S x hx, hU] at he
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (by simpa using he)
  have hRpow : x.R ^ (3 * h n) * x.R ^ 2 = 0 := by
    have he := h2
    simp only [auxiliary₂, auxiliary₁, hU, hV, zero_pow h3h,
      mul_zero, zero_sub, sub_zero] at he
    linear_combination -he
  have hR : x.R = 0 := by
    rcases mul_eq_zero.mp hRpow with hp | hp
    · exact (pow_eq_zero_iff h3h).mp hp
    · exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hp
  apply hS
  rw [← hx.1, hR]
  simp [lang, Nat.ne_of_gt (q_pos n)]

theorem auxiliary₈_zero_implies_parameter_zero (n : ℕ) (S : K)
    (x : Coordinates K) (hx : IsSolution n S x) (h8 : auxiliary₈ n x = 0) :
    S = 0 := by
  by_contra hS
  exact auxiliary₈_ne_zero_of_parameter_ne_zero n S x hx hS h8

end Ree.CoordinateChange
