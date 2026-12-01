/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

namespace Ladic
open Polynomial

/-- The reciprocal normalization of a polynomial with vanishing constant
coefficient modulo a residue map has a simple nonzero residual root. -/
theorem nonmonicSimpleRoot_residuePolynomial
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R[X]) (φ : R →+* S) (hc : f.coeff 0 ≠ 0)
    (hN : 1 ≤ f.natDegree) (hφ : φ (f.coeff 0) = 0) :
    f.reverse.integralNormalization.map φ =
      X ^ f.natDegree + C (φ (f.coeff 1)) * X ^ (f.natDegree - 1) := by
  have hf : f ≠ 0 := by intro h; simp [h] at hc
  have hrev : f.reverse ≠ 0 := by simpa using hf
  have htrail : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hc)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hlc : f.reverse.leadingCoeff = f.coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff, htrail]
  ext i
  rw [coeff_map]
  by_cases hi : i = f.natDegree
  · subst i
    rw [← hdeg, integralNormalization_coeff_natDegree hrev, map_one]
    simp [hdeg, coeff_X_pow, coeff_C_mul, show f.natDegree ≠ f.natDegree - 1 by omega]
  · rw [integralNormalization_coeff_ne_natDegree (by simpa [hdeg] using hi), hdeg, hlc,
      map_mul, map_pow, hφ]
    by_cases hj : i = f.natDegree - 1
    · subst i
      rw [Nat.sub_self, pow_zero, mul_one, coeff_reverse,
        revAt_le (by omega : f.natDegree - 1 ≤ f.natDegree)]
      have he : f.natDegree - (f.natDegree - 1) = 1 := by omega
      rw [he]
      simp [coeff_X_pow, coeff_C_mul, hi]
    · by_cases hik : i < f.natDegree - 1
      · have hp : f.natDegree - 1 - i ≠ 0 := by omega
        rw [zero_pow hp, mul_zero]
        simp [coeff_X_pow, coeff_C_mul, hi, hj]
      · have hlarge : f.natDegree < i := by omega
        rw [coeff_eq_zero_of_natDegree_lt (by simpa [hdeg] using hlarge), map_zero, zero_mul]
        simp [coeff_X_pow, coeff_C_mul, hi, hj]

end Ladic
