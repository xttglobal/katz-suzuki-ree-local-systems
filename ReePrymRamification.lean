/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymCubicFunctionField
import Ladic.PrimeASTranslation

/-! A uniformizer for a cubic Artin–Schreier curve at its unique place
over infinity, and the exact displacement of the uniformizer by each
nonidentity translation. The construction works over every constant
field of characteristic three. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Polynomial Ladic
set_option backward.isDefEq.respectTransparency false
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [CharP k 3]
local notation "Γ" => WithZero (Multiplicative ℤ)

theorem cubicGenerator_pole (f : k[X]) (pos : 0 < f.natDegree) (x y : F)
    (eqn : y^3-y = aeval x f) (v : Valuation F Γ) [v.IsTrivialOn k]
    (hx : v x = WithZero.exp (3:ℤ)) : v y = WithZero.exp (f.natDegree : ℤ) := by
  have vx : 1 < v x := by rw [hx,← WithZero.exp_zero, WithZero.exp_lt_exp]; decide
  have nonzero : f ≠ 0 := fun h => by simp [h] at pos
  have valf := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x vx nonzero
  have vy : 1 < v y := by
    by_contra! h
    have bound := (v.map_sub (y^3) y).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le h) h)
    rw [eqn,valf] at bound
    exact (one_lt_pow₀ vx pos.ne').not_ge bound
  have diff : v (y^3-y) = (v y)^3 := by
    rw [sub_eq_add_neg,v.map_add_eq_of_lt_left, map_pow]
    rw [v.map_neg,map_pow]
    simpa only [pow_one] using (pow_lt_pow_right₀ vy (by decide : 1 < 3))
  rw [eqn,valf,hx] at diff
  have h := congrArg WithZero.log diff
  simp only [WithZero.log_pow,WithZero.log_exp,nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [← WithZero.exp_log (ne_of_gt (zero_lt_one.trans vy))]
  congr 1
  omega

/-- If d=3a+1 use x^a/y; if d=3a+2 use y/x^(a+1). -/
def cubicInfinityParameter (d : ℕ) (x y : F) : F :=
  if d % 3 = 1 then x^(d/3) / y else y / x^(d/3+1)

theorem cubicInfinityParameter_value (d : ℕ) (hd : ¬3 ∣ d) (x y : F) (v : Valuation F Γ)
    (hx : v x = WithZero.exp (3:ℤ)) (hy : v y = WithZero.exp (d : ℤ)) :
    v (cubicInfinityParameter d x y) = WithZero.exp (-1:ℤ) := by
  have mod3 : d % 3 ≠ 0 := by omega
  by_cases h : d % 3 = 1
  · rw [cubicInfinityParameter,if_pos h,map_div₀,map_pow,hx,hy,← WithZero.exp_nsmul,← WithZero.exp_sub]
    congr 1
    simp only [nsmul_eq_mul]
    omega
  · rw [cubicInfinityParameter,if_neg h,map_div₀,map_pow,hx,hy,← WithZero.exp_nsmul,← WithZero.exp_sub]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_add,Nat.cast_one]
    omega

theorem cubicInfinityParameter_displacement (d : ℕ) (hd : ¬3 ∣ d) (x y z : F)
    (v : Valuation F Γ) (hx : v x = WithZero.exp (3:ℤ))
    (hy : v y = WithZero.exp (d : ℤ)) (hz : v z = 1) :
    v (cubicInfinityParameter d x (y+z) - cubicInfinityParameter d x y) =
      WithZero.exp (-(d:ℤ)-1) := by
  have pos : 0 < d := by omega
  have vgt : 1 < v y := by rw [hy,← WithZero.exp_zero,WithZero.exp_lt_exp]; exact_mod_cast pos
  have hsum : v (y+z) = v y := v.map_add_eq_of_lt_left (hz ▸ vgt)
  have nzy : y ≠ 0 := by intro eq; simpa [eq] using vgt
  have nzs : y+z ≠ 0 := by intro eq; rw [eq,map_zero] at hsum; exact (zero_lt_one.trans vgt).ne hsum
  have nzx : x ≠ 0 := by intro eq; rw [eq,map_zero] at hx; exact WithZero.exp_ne_zero hx.symm
  have π := cubicInfinityParameter_value d hd x y v hx hy
  by_cases h : d % 3 = 1
  · have eq : cubicInfinityParameter d x (y+z) - cubicInfinityParameter d x y =
          -cubicInfinityParameter d x y * z / (y+z) := by
      simp only [cubicInfinityParameter,if_pos h]
      field_simp [nzy,nzs]; ring
    rw [eq,map_div₀,map_mul,v.map_neg,π,hz,mul_one,hsum,hy,← WithZero.exp_sub]
    congr 1; omega
  · have eq : cubicInfinityParameter d x (y+z) - cubicInfinityParameter d x y =
          cubicInfinityParameter d x y * z / y := by
      simp only [cubicInfinityParameter,if_neg h]
      field_simp [nzy,nzx]; ring
    rw [eq,map_div₀,map_mul,π,hz,mul_one,hy,← WithZero.exp_sub]
    congr 1; omega

end Ree.DefiningField.PrymModel
