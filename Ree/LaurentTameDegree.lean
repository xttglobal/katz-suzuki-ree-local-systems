/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentTowerValuation
public import Ladic.LaurentEisenstein

@[expose] public section

namespace Ree.LaurentTower

open Polynomial

noncomputable def parameter (n : ℕ) : Base n :=
  algebraMap (PowerSeries (Constants n)) (Base n) PowerSeries.X

theorem quotient_inverse (n : ℕ) : (quotient n)⁻¹ = parameter n := by
  rw [quotient, HahnSeries.inv_single, inv_one, neg_neg]
  exact HahnSeries.ofPowerSeries_X.symm

theorem pole_ne_zero (n : ℕ) : pole n ≠ 0 := by
  intro he
  have hv := (pole_value n).1
  rw [he, map_zero] at hv
  exact not_lt_of_ge zero_le hv

noncomputable def tamePolynomial (n : ℕ) : (Base n)[X] :=
  X ^ (q n - 1) - C (parameter n)

theorem tamePolynomial_irreducible (n : ℕ) : Irreducible (tamePolynomial n) := by
  have hd : (1 : (PowerSeries (Constants n))[X]).natDegree < q n - 1 := by
    rw [natDegree_one]
    exact Nat.sub_pos_of_lt (q_gt_one n)
  have hi := Ladic.eisensteinPerturbation_irreducible (Constants n) (q n - 1) 1 hd
    (by simp)
  simpa only [Ladic.eisensteinPerturbation, Polynomial.map_one, mul_one,
    tamePolynomial, parameter] using hi

theorem tamePolynomial_root (n : ℕ) : aeval (pole n)⁻¹ (tamePolynomial n) = 0 := by
  simp only [tamePolynomial, map_sub, map_pow, aeval_X, aeval_C]
  rw [inv_pow, quotient_equation, ← map_inv₀, quotient_inverse, sub_self]

theorem inverse_pole_minpoly (n : ℕ) :
    minpoly (Base n) (pole n)⁻¹ = tamePolynomial n :=
  (minpoly.eq_of_irreducible_of_monic (tamePolynomial_irreducible n) (tamePolynomial_root n)
    (monic_X_pow_sub_C _ (Nat.sub_pos_of_lt (q_gt_one n)).ne')).symm

noncomputable def tameField (n : ℕ) : IntermediateField (Base n) (Extension n) :=
  IntermediateField.adjoin (Base n) {pole n}

/-- The constructed tame subfield has its full expected degree. -/
theorem tameField_finrank (n : ℕ) : Module.finrank (Base n) (tameField n) = q n - 1 := by
  rw [tameField, ← Ladic.adjoin_inverse (pole n)]
  calc
    _ = (minpoly (Base n) (pole n)⁻¹).natDegree :=
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := Base n) (pole n)⁻¹)
    _ = (tamePolynomial n).natDegree := congrArg Polynomial.natDegree (inverse_pole_minpoly n)
    _ = q n - 1 := natDegree_X_pow_sub_C

theorem tame_degree_dvd (n : ℕ) : q n - 1 ∣ Module.finrank (Base n) (Extension n) := by
  refine ⟨Module.finrank (tameField n) (Extension n), ?_⟩
  rw [← tameField_finrank n]
  exact (Module.finrank_mul_finrank (Base n) (tameField n) (Extension n)).symm

end Ree.LaurentTower
