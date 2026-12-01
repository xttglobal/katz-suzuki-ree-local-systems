/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The rational-function extension degree of -X^{-1}+P(X). The reduced
denominator is exactly X, with no cancellation, since the numerator XP-1
has constant coefficient -1. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K : Type*} [Field K]

theorem rationalSimplePole_num_denom (p : K[X]) :
    let y : RatFunc K := -RatFunc.X⁻¹ + algebraMap K[X] (RatFunc K) p
    y.num = X * p - 1 ∧ y.denom = X := by
  let y : RatFunc K := -RatFunc.X⁻¹ + algebraMap K[X] (RatFunc K) p
  let N : K[X] := X * p - 1
  have hc : IsCoprime N (X : K[X]) := ⟨-1, p, by dsimp [N]; ring⟩
  have hy : y = algebraMap K[X] (RatFunc K) N /
      algebraMap K[X] (RatFunc K) X := by
    dsimp [y, N]
    simp only [map_sub, map_mul, map_one, RatFunc.algebraMap_X]
    field_simp [RatFunc.X_ne_zero] <;> ring
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff (X_ne_zero : (X : K[X]) ≠ 0)).mpr hy
  have hdiv : y.denom ∣ (X : K[X]) := (RatFunc.isCoprime_num_denom y).symm.dvd_of_dvd_mul_left
    (hcross.symm ▸ dvd_mul_left y.denom N)
  have hdiv' : (X : K[X]) ∣ y.denom := hc.symm.dvd_of_dvd_mul_left
    (hcross ▸ dvd_mul_left (X : K[X]) y.num)
  have hden : y.denom = X := Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff
    hdiv (Polynomial.natDegree_le_of_dvd hdiv' (RatFunc.monic_denom y).ne_zero)
    ((RatFunc.monic_denom y).leadingCoeff.trans monic_X.leadingCoeff.symm)
  refine ⟨?_, hden⟩
  apply mul_right_cancel₀ (X_ne_zero : (X : K[X]) ≠ 0)
  simpa only [hden] using hcross

theorem rationalSimplePole_degree (p : K[X]) (hp : p ≠ 0) :
    let y : RatFunc K := -RatFunc.X⁻¹ + algebraMap K[X] (RatFunc K) p
    max y.num.natDegree y.denom.natDegree = p.natDegree + 1 := by
  have hn := rationalSimplePole_num_denom p
  dsimp only at hn ⊢
  rw [hn.1, hn.2, natDegree_sub_eq_left_of_natDegree_lt,
    natDegree_X_mul hp, natDegree_X]
  · exact max_eq_left (Nat.le_add_left 1 p.natDegree)
  · rw [natDegree_X_mul hp, natDegree_one]
    exact Nat.zero_lt_succ _

theorem rationalSimplePole_finrank (p : K[X]) (hp : p ≠ 0) :
    let y : RatFunc K := -RatFunc.X⁻¹ + algebraMap K[X] (RatFunc K) p
    Module.finrank (IntermediateField.adjoin K {y}) (RatFunc K) = p.natDegree + 1 := by
  exact (RatFunc.finrank_eq_max_natDegree _).trans (rationalSimplePole_degree p hp)

end Ladic
