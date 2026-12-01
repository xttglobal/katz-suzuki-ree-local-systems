/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlanePresentationSource

/-! Timpanella, arXiv:2609.15951v1, (7) and Theorem 3.5. At the marked
place the displayed quotient has precisely the pole order of the wild
branch index. All valuation assertions here follow from the equation
and the concrete place construction. -/
noncomputable section
namespace Suzuki.GrossPlane
open WithZero
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
local notation "k" => GeometricConstants
variable (n : ℕ)

def wildIndex := q n ^ 2 * (q n - 1)
def borelCoordinate := (R n ^ q n + R n) ^ (q n - 1)

def dicksonNumerator {E : Type*} [Semiring E] (x : E) :=
  1 + x ^ q n + x ^ (q n + 2 * h n) + x ^ (q n + 2 * h n + 1)

def quotientCoordinate := dicksonNumerator n (borelCoordinate n) ^ e n /
  borelCoordinate n ^ (q n ^ 2)

theorem coxeter_product : (q n + 2*h n + 1) * e n = q n ^ 2 + 1 := by
  have h₁ := e_add_twice_h n
  have h₂ := q_eq n
  nlinarith only [h₁, h₂, congrArg (fun t : ℕ => t * (q n + 2*h n + 1)) h₁]

theorem wildIndex_pos : 0 < wildIndex n := by
  have hq := q_gt_one n
  exact Nat.mul_pos (pow_pos (by omega) _) (by omega)

theorem place_borelCoordinate : place n (borelCoordinate n) = exp (wildIndex n : ℤ) := by
  have hq := q_gt_one n
  have hlt : place n (R n) < place n (R n ^ q n) := by
    rw [map_pow,place_R,← exp_nsmul,exp_lt_exp,nsmul_eq_mul]
    exact_mod_cast (show q n < q n * q n by nlinarith)
  rw [borelCoordinate,map_pow,(place n).map_add_eq_of_lt_left hlt,map_pow,place_R,
    ←exp_nsmul,←exp_nsmul]
  congr 1
  simp only [nsmul_eq_mul,wildIndex,Nat.cast_mul,Nat.cast_pow]
  ring

private theorem dickson_value {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation E Γ) (x : E) (hx : 1 < v x) :
    v (dicksonNumerator n x) = v x ^ (q n + 2*h n + 1) := by
  have hq := q_gt_one n
  have hh := h_pos n
  have h₁ : v (1:E) < v (x ^ q n) := by rw [map_one,map_pow]; exact one_lt_pow₀ hx (by omega)
  have h₂ : v (1 + x ^ q n) < v (x ^ (q n + 2*h n)) := by
    rw [v.map_add_eq_of_lt_right h₁,map_pow,map_pow]
    exact pow_lt_pow_right₀ hx (by omega)
  have h₃ : v (1 + x ^ q n + x ^ (q n + 2*h n)) < v (x ^ (q n + 2*h n + 1)) := by
    rw [v.map_add_eq_of_lt_right h₂,map_pow,map_pow]
    exact pow_lt_pow_right₀ hx (by omega)
  rw [dicksonNumerator,v.map_add_eq_of_lt_right h₃,map_pow]

theorem place_quotientCoordinate : place n (quotientCoordinate n) = exp (wildIndex n : ℤ) := by
  have hpos : 1 < place n (borelCoordinate n) := by
    rw [place_borelCoordinate,← exp_zero,exp_lt_exp]
    exact_mod_cast wildIndex_pos n
  rw [quotientCoordinate,map_div₀,map_pow,map_pow,dickson_value n _ _ hpos,←pow_mul,
    coxeter_product,pow_succ,mul_div_cancel_left₀ _ (pow_ne_zero _ (ne_zero_of_lt hpos)),
    place_borelCoordinate]

theorem quotient_transcendental : Transcendental k (quotientCoordinate n) := by
  letI := trivialOnConstants (place n)
  have h : 1 < place n (quotientCoordinate n) := by
    rw [place_quotientCoordinate,← exp_zero,exp_lt_exp]
    exact_mod_cast wildIndex_pos n
  apply Valuation.transcendental_of_ne_one k (v := place n) _ _ h.ne'
  intro hz
  rw [hz,map_zero] at h
  exact (not_lt_of_ge zero_le) h

def quotientMap : RatFunc k →ₐ[k] FieldModel n :=
  rationalEval (quotientCoordinate n) (quotient_transcendental n)

theorem quotientMap_X : quotientMap n RatFunc.X = quotientCoordinate n := rationalEval_X _ _

end Suzuki.GrossPlane
