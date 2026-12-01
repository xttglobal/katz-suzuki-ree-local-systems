/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASInfinityCoordinates
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! Coordinate extension over arbitrary valuation rings. The argument uses
their fraction fields and monic quadratic equations. -/

namespace Suzuki

open Polynomial

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F]

omit [IsDomain R] [IsFractionRing R F] in
theorem quadratic_root_isIntegral (b c : R) (x : F)
    (hx : x ^ 2 + algebraMap R F b * x = algebraMap R F c) : IsIntegral R x := by
  refine ⟨X ^ 2 + C b * X - C c, ?_, ?_⟩
  · rw [add_sub_assoc, sub_eq_add_neg, ← map_neg]
    exact monic_X_pow_add degree_linear_lt
  · simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_eq_zero.mpr hx

theorem valuation_quadratic_root [ValuationRing R] (b c : R) (x : F)
    (hx : x ^ 2 + algebraMap R F b * x = algebraMap R F c) :
    ∃ y : R, algebraMap R F y = x :=
  IsIntegrallyClosed.algebraMap_eq_of_integral (quadratic_root_isIntegral b c x hx)

theorem quadraticInfinity_affine_change (m : ℕ) (z w : F) (hz : z ≠ 0)
    (hw : w ^ 2 + w * z ^ (m + 1) = z + z ^ (m + 1)) :
    (w * (z⁻¹) ^ (m + 1)) ^ 2 + w * (z⁻¹) ^ (m + 1) =
      (z⁻¹) ^ (m + 1) + (z⁻¹) ^ (2 * m + 1) := by
  have hp : z ^ (m + 1) * (z⁻¹) ^ (m + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
  calc
    _ = (w ^ 2 + w * z ^ (m + 1)) * ((z⁻¹) ^ (m + 1)) ^ 2 := by
      rw [add_mul, mul_pow]
      congr 1
      calc
        _ = w * (z ^ (m + 1) * (z⁻¹) ^ (m + 1)) * (z⁻¹) ^ (m + 1) := by rw [hp, mul_one]
        _ = _ := by ring
    _ = (z + z ^ (m + 1)) * (z⁻¹) ^ ((m + 1) * 2) := by rw [hw, pow_mul]
    _ = (z⁻¹) ^ (2 * m + 1) + (z⁻¹) ^ (m + 1) := by
      rw [add_mul]
      congr 1
      · nth_rw 1 [← pow_one z]
        rw [show (m + 1) * 2 = 1 + (2 * m + 1) by omega, inverse_power_cancel z hz]
      · rw [show (m + 1) * 2 = (m + 1) + (m + 1) by omega, inverse_power_cancel z hz]
    _ = _ := add_comm _ _

theorem quadraticAS_valuation_coordinates [ValuationRing R] (m : ℕ) (u v : F)
    (hv : v ^ 2 + v = u ^ (m + 1) + u ^ (2 * m + 1)) :
    (∃ a b : R, algebraMap R F a = u ∧ algebraMap R F b = v ∧
      b ^ 2 + b = a ^ (m + 1) + a ^ (2 * m + 1)) ∨
    (u ≠ 0 ∧ ∃ a b : R, algebraMap R F a = u⁻¹ ∧
      algebraMap R F b = v * (u⁻¹) ^ (m + 1) ∧
      b ^ 2 + b * a ^ (m + 1) = a + a ^ (m + 1)) := by
  by_cases hu : ∃ a : R, algebraMap R F a = u
  · obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := valuation_quadratic_root (1 : R)
      (a ^ (m + 1) + a ^ (2 * m + 1)) v (by simpa [ha] using hv)
    refine Or.inl ⟨a, b, ha, hb, ?_⟩
    apply IsFractionRing.injective R F
    simpa only [map_add, map_pow, ha, hb] using hv
  · have hu0 : u ≠ 0 := by rintro rfl; exact hu ⟨0, map_zero _⟩
    obtain ⟨a, ha⟩ := (ValuationRing.isInteger_or_isInteger R u).resolve_left hu
    have hw := quadraticAS_infinity_change m u v hu0 hv
    obtain ⟨b, hb⟩ := valuation_quadratic_root (a ^ (m + 1))
      (a + a ^ (m + 1)) (v * (u⁻¹) ^ (m + 1)) (by simpa [ha, mul_comm] using hw)
    refine Or.inr ⟨hu0, a, b, ha, hb, ?_⟩
    apply IsFractionRing.injective R F
    simpa only [map_add, map_mul, map_pow, ha, hb] using hw

theorem quadraticInfinity_valuation_coordinates [ValuationRing R] (m : ℕ) (z w : F)
    (hw : w ^ 2 + w * z ^ (m + 1) = z + z ^ (m + 1)) :
    (∃ a b : R, algebraMap R F a = z ∧ algebraMap R F b = w ∧
      b ^ 2 + b * a ^ (m + 1) = a + a ^ (m + 1)) ∨
    (z ≠ 0 ∧ ∃ a b : R, algebraMap R F a = z⁻¹ ∧
      algebraMap R F b = w * (z⁻¹) ^ (m + 1) ∧
      b ^ 2 + b = a ^ (m + 1) + a ^ (2 * m + 1)) := by
  by_cases hz : ∃ a : R, algebraMap R F a = z
  · obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := valuation_quadratic_root (a ^ (m + 1)) (a + a ^ (m + 1)) w
      (by simpa [ha, mul_comm] using hw)
    refine Or.inl ⟨a, b, ha, hb, ?_⟩
    apply IsFractionRing.injective R F
    simpa only [map_add, map_mul, map_pow, ha, hb] using hw
  · have hz0 : z ≠ 0 := by rintro rfl; exact hz ⟨0, map_zero _⟩
    obtain ⟨a, ha⟩ := (ValuationRing.isInteger_or_isInteger R z).resolve_left hz
    have hv := quadraticInfinity_affine_change m z w hz0 hw
    obtain ⟨b, hb⟩ := valuation_quadratic_root (1 : R)
      (a ^ (m + 1) + a ^ (2 * m + 1)) (w * (z⁻¹) ^ (m + 1)) (by simpa [ha] using hv)
    refine Or.inr ⟨hz0, a, b, ha, hb, ?_⟩
    apply IsFractionRing.injective R F
    simpa only [map_add, map_pow, ha, hb] using hv

end Suzuki
