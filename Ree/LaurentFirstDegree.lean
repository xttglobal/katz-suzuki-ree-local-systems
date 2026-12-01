/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentTameDegree

@[expose] public section

/-! Exact degree of the first coordinate subfield of the constructed Laurent
tower. The reciprocal equation is Eisenstein; no ramification or extension
degree assumption is used. This does not compute the two remaining wild steps. -/

namespace Ree.LaurentTower

open Polynomial

private theorem perturbation_degree (n : ℕ) (A : Type*) [CommRing A] [Nontrivial A] :
    (((1 : A[X]) - X ^ (q n - 1)) ^ (q n - 1)).natDegree < q n * (q n - 1) := by
  have hbase : ((1 : A[X]) - X ^ (q n - 1)).natDegree ≤ q n - 1 := by
    simpa only [natDegree_one, natDegree_X_pow, zero_max] using
      natDegree_sub_le (1 : A[X]) (X ^ (q n - 1))
  apply (natDegree_pow_le_of_le (q n - 1) hbase).trans_lt
  exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (q_pos n) (by decide))
    (Nat.sub_pos_of_lt (q_gt_one n))

private theorem perturbation_constant (n : ℕ) (A : Type*) [CommRing A] :
    (((1 : A[X]) - X ^ (q n - 1)) ^ (q n - 1)).coeff 0 = 1 := by
  change constantCoeff (((1 : A[X]) - X ^ (q n - 1)) ^ (q n - 1)) = 1
  rw [map_pow, map_sub, map_one, map_pow]
  simp [constantCoeff_apply, (Nat.sub_pos_of_lt (q_gt_one n)).ne']

noncomputable def firstPolynomial (n : ℕ) : (Base n)[X] :=
  Ladic.eisensteinPerturbation (q n * (q n - 1)) (parameter n)
    ((1 - X ^ (q n - 1)) ^ (q n - 1))

theorem firstPolynomial_irreducible (n : ℕ) : Irreducible (firstPolynomial n) := by
  have hi := Ladic.eisensteinPerturbation_irreducible (Constants n) (q n * (q n - 1))
    ((1 - X ^ (q n - 1)) ^ (q n - 1))
    (perturbation_degree n (PowerSeries (Constants n)))
    (perturbation_constant n (PowerSeries (Constants n)))
  simpa only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X,
    firstPolynomial, parameter] using hi

theorem R_ne_zero (n : ℕ) : (coordinates n).R ≠ 0 := by
  intro he
  have hv := (R_value n).1
  rw [he, map_zero] at hv
  exact not_lt_of_ge zero_le hv

theorem firstPolynomial_root (n : ℕ) : aeval (coordinates n).R⁻¹ (firstPolynomial n) = 0 := by
  let r := (coordinates n).R
  have hr : r ≠ 0 := R_ne_zero n
  have hq : q n - 1 + 1 = q n := Nat.sub_add_cancel (q_pos n)
  have hc : r⁻¹ ^ (q n - 1) * r ^ q n = r := by
    calc
      _ = (r ^ (q n - 1))⁻¹ * (r ^ (q n - 1) * r) := by
        rw [inv_pow, ← pow_succ, hq]
      _ = r := inv_mul_cancel_left₀ (pow_ne_zero _ hr) r
  have he : (1 - r⁻¹ ^ (q n - 1)) * r ^ q n = pole n := by
    rw [sub_mul, one_mul, hc]
    exact (equations n).1
  have hp : (1 - r⁻¹ ^ (q n - 1)) ^ (q n - 1) *
      r ^ (q n * (q n - 1)) = pole n ^ (q n - 1) := by
    rw [pow_mul, ← mul_pow, he]
  have hz : algebraMap (Base n) (Extension n) (parameter n) =
      (pole n ^ (q n - 1))⁻¹ := by
    rw [quotient_equation, ← map_inv₀, quotient_inverse]
  change aeval r⁻¹ (firstPolynomial n) = 0
  simp only [firstPolynomial, Ladic.eisensteinPerturbation, map_sub, map_pow,
    map_mul, map_one, aeval_X, aeval_C]
  apply sub_eq_zero.mpr
  apply mul_right_cancel₀ (pow_ne_zero (q n * (q n - 1)) hr)
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr), mul_assoc, hp, hz,
    inv_mul_cancel₀ (pow_ne_zero _ (pole_ne_zero n))]

theorem inverse_R_minpoly (n : ℕ) :
    minpoly (Base n) (coordinates n).R⁻¹ = firstPolynomial n :=
  (minpoly.eq_of_irreducible_of_monic (firstPolynomial_irreducible n) (firstPolynomial_root n)
    (Ladic.eisensteinPerturbation_monic _ _ _ (perturbation_degree n (Base n)))).symm

noncomputable def firstField (n : ℕ) : IntermediateField (Base n) (Extension n) :=
  IntermediateField.adjoin (Base n) {(coordinates n).R}

theorem firstField_finrank (n : ℕ) :
    Module.finrank (Base n) (firstField n) = q n * (q n - 1) := by
  rw [firstField, ← Ladic.adjoin_inverse (coordinates n).R]
  calc
    _ = (minpoly (Base n) (coordinates n).R⁻¹).natDegree :=
      IntermediateField.adjoin.finrank
        (Algebra.IsIntegral.isIntegral (R := Base n) (coordinates n).R⁻¹)
    _ = (firstPolynomial n).natDegree := congrArg Polynomial.natDegree (inverse_R_minpoly n)
    _ = q n * (q n - 1) :=
      Ladic.eisensteinPerturbation_natDegree _ _ _ (perturbation_degree n (Base n))

theorem first_degree_dvd (n : ℕ) :
    q n * (q n - 1) ∣ Module.finrank (Base n) (Extension n) := by
  refine ⟨Module.finrank (firstField n) (Extension n), ?_⟩
  rw [← firstField_finrank n]
  exact (Module.finrank_mul_finrank (Base n) (firstField n) (Extension n)).symm

end Ree.LaurentTower
