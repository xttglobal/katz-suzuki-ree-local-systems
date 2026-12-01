/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.TameLaurent
import Mathlib.RingTheory.Valuation.Extension

/-! Valuation formulas for the proved Laurent-series rescaling and
power-substitution maps, and the normalized valuation on the tame base.
-/

namespace Suzuki

variable (k : Type*) [Field k]

theorem laurent_integral_unit_value (f : PowerSeries k) (hf : IsUnit f) :
    Valued.v (seriesInclusion k f) = 1 := by
  obtain ⟨u, rfl⟩ := hf
  have hi := integral_series_valuation k (↑u⁻¹ : PowerSeries k)
  have he : Valued.v (seriesInclusion k (u : PowerSeries k)) * Valued.v (seriesInclusion k (↑u⁻¹ : PowerSeries k)) = 1 := by
    rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
  apply le_antisymm (integral_series_valuation k _)
  calc
    1 = _ := he.symm
    _ ≤ Valued.v (seriesInclusion k (u : PowerSeries k)) * 1 := mul_le_mul_of_nonneg_left hi zero_le
    _ = _ := mul_one _

theorem laurent_value_of_ne_zero (x : LaurentSeries k) (hx : x ≠ 0) :
    Valued.v x = WithZero.exp (-x.order) := by
  have hu : IsUnit x.powerSeriesPart := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hx
  conv_lhs => rw [← x.single_order_mul_powerSeriesPart]
  rw [map_mul]
  change Valued.v (HahnSeries.single x.order (1 : k)) * Valued.v (seriesInclusion k x.powerSeriesPart) = _
  rw [laurent_integral_unit_value k _ hu, mul_one, LaurentSeries.valuation_single_zpow]

theorem laurentScaling_order (a : kˣ) (x : LaurentSeries k) : (laurentScaling k a x).order = x.order := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  · rw [HahnSeries.order_of_ne ((_root_.map_ne_zero _).mpr hx), HahnSeries.order_of_ne hx]
    simp only [laurentScaling_support]

theorem laurentScaling_value (a : kˣ) (x : LaurentSeries k) : Valued.v (laurentScaling k a x) = Valued.v x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [laurent_value_of_ne_zero k _ ((_root_.map_ne_zero _).mpr hx), laurent_value_of_ne_zero k x hx, laurentScaling_order]

theorem laurentPower_order (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k) :
    (laurentPower k m hm x).order = (m : ℤ) * x.order := by
  by_cases hx : x = 0
  · simp [hx]
  · have he := HahnSeries.orderTop_embDomain
      (f := ⟨⟨integerExponentScale m, (integerExponentScale_strictMono m hm).injective⟩,
        (integerExponentScale_strictMono m hm).le_iff_le⟩) (x := x)
    change (laurentPower k m hm x).orderTop = WithTop.map (integerExponentScale m) x.orderTop at he
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.map_coe] at he
    exact WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero ((_root_.map_ne_zero _).mpr hx)).trans he)

theorem laurentPower_value (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k) :
    Valued.v (laurentPower k m hm x) = Valued.v x ^ m := by
  by_cases hx : x = 0
  · simp [hx, hm]
  · rw [laurent_value_of_ne_zero k _ ((_root_.map_ne_zero _).mpr hx), laurent_value_of_ne_zero k x hx, laurentPower_order]
    rw [← WithZero.exp_nsmul]
    congr 1
    simp

variable (n : ℕ) (c : SuzukiField n →+* k)

theorem tameBase_value (η : (SuzukiField n)ˣ) (x : LaurentSeries k) : Valued.v (tameBase k n c η x) = Valued.v x :=
  laurentScaling_value k _ x

noncomputable def tameValuation : Valuation (TameBaseField k n c) (WithZero (Multiplicative ℤ)) :=
  (Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).comap (tameLaurentEquiv k n c).symm.toRingHom

theorem tameValuation_apply (x : TameBaseField k n c) : tameValuation k n c x = Valued.v ((tameLaurentEquiv k n c).symm x) := rfl

theorem tameValuation_coe_power (x : TameBaseField k n c) :
    Valued.v (x : LaurentSeries k) = tameValuation k n c x ^ (q n - 1) := by
  have he := congrArg (fun y : TameBaseField k n c => (y : LaurentSeries k)) ((tameLaurentEquiv k n c).apply_symm_apply x)
  rw [tameLaurentEquiv_coe] at he
  rw [← he, laurentPower_value, tameValuation_apply]

theorem tameValuation_parameter : tameValuation k n c (tameQuotientParameter k n c) = WithZero.exp (-1 : ℤ) := by
  rw [tameValuation_apply, ← tameLaurentEquiv_parameter, AlgEquiv.symm_apply_apply]
  simpa only [pow_one, Nat.cast_one] using localParameter_pow_valuation k 1

instance tameBaseValuation_extends : (tameValuation k n c).HasExtension
    (Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))) where
  val_isEquiv_comap x y := by
    change tameValuation k n c x ≤ tameValuation k n c y ↔ Valued.v (x : LaurentSeries k) ≤ Valued.v (y : LaurentSeries k)
    rw [tameValuation_coe_power, tameValuation_coe_power,
      pow_le_pow_iff_left₀ zero_le zero_le (by have := q_gt_one n; omega : q n - 1 ≠ 0)]

end Suzuki
