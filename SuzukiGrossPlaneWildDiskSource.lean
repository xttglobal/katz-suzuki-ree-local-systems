/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneInvariantSource

/-! On the branch where the Borel coordinate has a pole, its inverse is
the unique integral solution of the reciprocal quotient equation.
This identifies the affine stabilizer directly from the quotient. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
variable (n : ℕ) {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]

def reverseNumerator {A : Type*} [Semiring A] (s : A) :=
  1 + s + s ^ (2*h n + 1) + s ^ (q n + 2*h n + 1)

private theorem reverse_term (x : E) (hx : x ≠ 0) (a b N : ℕ) (hab : a+b=N) :
    x ^ N * (x⁻¹) ^ b = x ^ a := by
  rw [←hab,pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hx),mul_one]

theorem reverse_formula (x : E) (hx : x ≠ 0) :
    x ^ (q n + 2*h n + 1) * reverseNumerator n x⁻¹ = dicksonNumerator n x := by
  rw [reverseNumerator,mul_add,mul_add,mul_add,mul_one]
  have h₁ := reverse_term x hx (q n + 2*h n) 1 _ rfl
  rw [pow_one] at h₁
  rw [h₁,reverse_term x hx (q n) (2*h n + 1) _ (by omega),
    reverse_term x hx 0 _ _ (zero_add _),pow_zero,dicksonNumerator]
  ring

theorem reciprocal_equation (x : E) (hx : x ≠ 0)
    (t : E) (ht : t = dicksonNumerator n x ^ e n / x ^ (q n ^ 2)) (ht₀ : t ≠ 0) :
    x⁻¹ = t⁻¹ * (reverseNumerator n x⁻¹) ^ e n := by
  have ht' : t = x * reverseNumerator n x⁻¹ ^ e n := by
    rw [ht,←reverse_formula n x hx,mul_pow,←pow_mul,coxeter_product,pow_succ]
    field_simp
  rw [eq_comm,← div_eq_inv_mul,div_eq_iff ht₀,ht',←mul_assoc,inv_mul_cancel₀ hx,one_mul]

/-- Polynomial fixed-point uniqueness in a valuation ring with contracting multiplier. -/
private theorem integral_fixed_unique (v : Valuation E Γ) (w : E) (hw : v w < 1)
    (s u : v.valuationSubring) (P : v.valuationSubring[X])
    (hs : (s : E) = w * (P.eval s : v.valuationSubring))
    (hu : (u : E) = w * (P.eval u : v.valuationSubring)) : s = u := by
  obtain ⟨d,hd⟩ := Polynomial.sub_dvd_eval_sub s u P
  have hdiff : (s : E) - u = (w * d) * ((s : E) - u) := by
    calc
      (s : E) - u = w * (((P.eval s : v.valuationSubring) : E) - P.eval u) := by rw [mul_sub,←hs,←hu]
      _ = _ := by rw [show ((P.eval s : v.valuationSubring) : E) - P.eval u = ((s : E) - u) * d from congrArg Subtype.val hd]; ring
  by_contra hsu
  have hsu' : (s : E) - u ≠ 0 := sub_ne_zero.mpr (fun h => hsu (Subtype.ext h))
  have hone : w * (d : E) = 1 :=
    (mul_right_cancel₀ hsu') (hdiff.symm.trans (one_mul _).symm)
  have hdle : v (d:E) ≤ 1 := d.property
  have hlt : v (w * (d:E)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' hdle).trans_lt hw
  simp [hone] at hlt

theorem borel_unique_at_pole (v : Valuation E Γ) (w : E) (hw : v w < 1)
    (s u : E) (hs : v s ≤ 1) (hu : v u ≤ 1)
    (hs' : s = w * reverseNumerator n s ^ e n)
    (hu' : u = w * reverseNumerator n u ^ e n) : s = u := by
  let P : v.valuationSubring[X] := (reverseNumerator n X) ^ e n
  let a : v.valuationSubring := ⟨s,hs⟩
  let b : v.valuationSubring := ⟨u,hu⟩
  apply congrArg Subtype.val (integral_fixed_unique v w hw a b P _ _)
  · simpa [P,reverseNumerator,a] using hs'
  · simpa [P,reverseNumerator,b] using hu'

end Suzuki.GrossPlane
