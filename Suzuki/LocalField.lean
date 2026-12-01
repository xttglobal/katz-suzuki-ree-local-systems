/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.IntegralWitt
import Suzuki.CenterReduction
import Suzuki.BinomialGap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The Laurent series local field, its parameter and valuation, and the
coefficientwise nonlinear chart estimate. Mathlib uses a multiplicative
valuation: the additive bound `v(error) ≥ m` is written `|error| ≤ exp(-m)`.
-/

namespace Suzuki

abbrev GeometricConstants := AlgebraicClosure (ZMod 2)
abbrev GeometricLocalField := LaurentSeries GeometricConstants

variable (k : Type*) [Field k]

noncomputable def seriesInclusion : PowerSeries k →+* LaurentSeries k := algebraMap _ _

noncomputable def localParameter : LaurentSeries k := seriesInclusion k PowerSeries.X

noncomputable def localS : LaurentSeries k := (localParameter k)⁻¹

theorem localParameter_eq_single : localParameter k = HahnSeries.single 1 1 :=
  HahnSeries.ofPowerSeries_X

theorem localParameter_ne_zero : localParameter k ≠ 0 := by
  rw [localParameter_eq_single]
  simp

theorem localS_eq_single : localS k = HahnSeries.single (-1) 1 := by
  rw [localS, localParameter_eq_single, HahnSeries.inv_single, inv_one]

theorem localS_ne_zero : localS k ≠ 0 := inv_ne_zero (localParameter_ne_zero k)

theorem localS_order : (localS k).orderTop = (-1 : ℤ) := by
  rw [localS_eq_single, HahnSeries.orderTop_single one_ne_zero]

theorem localParameter_pow_valuation (m : ℕ) :
    Valued.v ((localParameter k) ^ m) = WithZero.exp (-(m : ℤ)) :=
  LaurentSeries.valuation_X_pow k m

theorem localS_valuation : Valued.v (localS k) = WithZero.exp (1 : ℤ) := by
  rw [localS_eq_single, LaurentSeries.valuation_single_zpow]
  simp

theorem integral_series_valuation (a : PowerSeries k) :
    Valued.v (seriesInclusion k a) ≤ 1 :=
  (PowerSeries.idealX k).valuation_le_one a

open Polynomial

theorem scaled_integral_coefficient_valuation (E : (PowerSeries k)[X]) (m j : ℕ) :
    Valued.v ((C ((localParameter k) ^ m) * E.map (seriesInclusion k)).coeff j) ≤
      WithZero.exp (-(m : ℤ)) := by
  rw [coeff_C_mul, coeff_map, map_mul, localParameter_pow_valuation]
  simpa using mul_le_mul_right (integral_series_valuation k (E.coeff j))
    (WithZero.exp (-(m : ℤ)))

variable [CharP k 2]

omit [CharP k 2] in
/-- The integral model embeds into exactly the original center polynomial. -/
theorem centerPolynomial_integral_model (n : ℕ) :
    centerPolynomial n (localS k) = C ((localS k) ^ (h n ^ 2)) *
      (integralCenter (k := k) n).map (seriesInclusion k) := by
  rw [integralCenter, normalizedCenter_map, ← localParameter]
  have hs := normalizedCenter_rescale n (localS k) (localS_ne_zero k)
  simpa [localS] using hs.symm

/-- The nonlinear remainder in `s*(a+w/s)^e`. -/
noncomputable def chartInputError (n : ℕ) (a : PowerSeries k) : (LaurentSeries k)[X] :=
  C (localS k) * (C (seriesInclusion k a) + C (localParameter k) * X) ^ e n -
    C (localS k * (seriesInclusion k a) ^ e n) -
      C ((seriesInclusion k a) ^ (e n - 1)) * X

theorem chartInputError_integral_factor (n : ℕ) (a : PowerSeries k) :
    ∃ E : (PowerSeries k)[X], chartInputError k n a =
      C ((localParameter k) ^ (2 * h n - 1)) * E.map (seriesInclusion k) := by
  obtain ⟨E, hE⟩ := chart_input_integral_error (seriesInclusion k) n a PowerSeries.X
    (localParameter_ne_zero k)
  refine ⟨E, ?_⟩
  change C (localS k) * (C (seriesInclusion k a) + C (localParameter k) * X) ^ e n =
    C (localS k * (seriesInclusion k a) ^ e n) +
      C ((seriesInclusion k a) ^ (e n - 1)) * X +
        C ((localParameter k) ^ (2 * h n - 1)) * E.map (seriesInclusion k) at hE
  unfold chartInputError
  linear_combination hE

/-- Every chart coefficient has additive valuation at least `2h-1`. -/
theorem chartInputError_coefficient_valuation (n : ℕ) (a : PowerSeries k) (j : ℕ) :
    Valued.v ((chartInputError k n a).coeff j) ≤ WithZero.exp (-((2 * h n - 1 : ℕ) : ℤ)) := by
  obtain ⟨E, hE⟩ := chartInputError_integral_factor k n a
  rw [hE]
  exact scaled_integral_coefficient_valuation k E _ j

theorem chartInputError_coefficient_positive (n : ℕ) (a : PowerSeries k) (j : ℕ) :
    Valued.v ((chartInputError k n a).coeff j) < 1 := by
  calc
    _ ≤ WithZero.exp (-((2 * h n - 1 : ℕ) : ℤ)) :=
      chartInputError_coefficient_valuation k n a j
    _ < WithZero.exp (0 : ℤ) := WithZero.exp_lt_exp.mpr (by have := h_pos n; omega)
    _ = 1 := WithZero.exp_zero

end Suzuki
