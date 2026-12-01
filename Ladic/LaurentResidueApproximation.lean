/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

/-! Integral Laurent series have their constant coefficient as residue.
These elementary lemmas use the X-adic valuation API. -/

namespace Ladic

open scoped WithZero

variable {k : Type*} [Field k]

theorem laurent_constant_le_one (a : k) :
    (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) (HahnSeries.C a) ≤ 1 :=
  (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨PowerSeries.C a, PowerSeries.coe_C a⟩

theorem laurent_residue_approx (x : LaurentSeries k)
    (hx : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) x ≤ 1) :
    ∃ a : k, (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) (x - HahnSeries.C a) < 1 := by
  obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe k x).mp hx
  refine ⟨PowerSeries.constantCoeff p, ?_⟩
  rw [← hp, ← PowerSeries.coe_C, ← PowerSeries.coe_sub,
    LaurentSeries.valuation_def, ← LaurentSeries.coe_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  change p - PowerSeries.C (PowerSeries.constantCoeff p) ∈ Ideal.span {PowerSeries.X}
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  simp

end Ladic
