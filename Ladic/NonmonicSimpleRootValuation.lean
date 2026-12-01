/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NonmonicSimpleRootFieldRecovery
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace Ladic
open Polynomial IsLocalRing

/-- A polynomial with integral coefficients, small constant coefficient and
unit linear coefficient has a root in the same valued field, with the exact
constant-coefficient valuation. Monicity is not required. -/
theorem nonmonicSimpleRoot_valuation
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]
    (f : v.valuationSubring[X])
    (hc : v ((f.coeff 0 : v.valuationSubring) : K) < 1)
    (ha : v ((f.coeff 1 : v.valuationSubring) : K) = 1) :
    ∃ x : v.valuationSubring, f.IsRoot x ∧
      v (x : K) = v ((f.coeff 0 : v.valuationSubring) : K) := by
  have hunit : IsUnit (f.coeff 1) :=
    (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one.mpr ha
  by_cases hzero : f.coeff 0 = 0
  · refine ⟨0, ?_, ?_⟩
    · simpa only [IsRoot, ← coeff_zero_eq_eval_zero] using hzero
    · simp [hzero]
  · obtain ⟨u, hu⟩ := nonmonicSimpleRoot_fieldRecovery
      v.valuationSubring.subtype Subtype.val_injective f hzero
      (v.mem_maximalIdeal_iff.mpr hc) hunit
    refine ⟨f.coeff 0 * (u⁻¹ : v.valuationSubringˣ), hu, ?_⟩
    have hvu : v (((u⁻¹ : v.valuationSubringˣ) : v.valuationSubring) : K) = 1 :=
      (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one.mp
        (u⁻¹ : v.valuationSubringˣ).isUnit
    change v (((f.coeff 0 : v.valuationSubring) : K) *
      (((u⁻¹ : v.valuationSubringˣ) : v.valuationSubring) : K)) = _
    rw [v.map_mul, hvu, mul_one]

end Ladic
