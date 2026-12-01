/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstExtensionPolynomial
import Suzuki.AdditivePolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A constructed degree-q extension of the Laurent series field, with a
generator satisfying `R^q+R=s`. The degree follows from Eisenstein
irreducibility, not from an assumed extension or assumed valuation.
-/

namespace Suzuki

open Polynomial

variable (k : Type*) [Field k] (n : ℕ)

instance firstReciprocal_irreducible :
    Fact (Irreducible (reciprocalTowerPolynomial n (localParameter k))) :=
  ⟨reciprocalTowerPolynomial_irreducible k n⟩

abbrev FirstExtension := AdjoinRoot (reciprocalTowerPolynomial n (localParameter k))

noncomputable instance firstExtension_finite : Module.Finite (LaurentSeries k) (FirstExtension k n) :=
  (reciprocalTowerPolynomial_monic n _).finite_adjoinRoot

theorem firstExtension_finrank : Module.finrank (LaurentSeries k) (FirstExtension k n) = q n := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (reciprocalTowerPolynomial_monic n _).ne_zero),
    AdjoinRoot.powerBasis_dim, reciprocalTowerPolynomial_natDegree]

noncomputable def firstUniformizer : FirstExtension k n :=
  AdjoinRoot.root (reciprocalTowerPolynomial n (localParameter k))

theorem firstUniformizer_equation :
    firstUniformizer k n ^ q n + algebraMap (LaurentSeries k) (FirstExtension k n) (localParameter k) *
      (firstUniformizer k n ^ (q n - 1) + 1) = 0 := by
  have hh : aeval (firstUniformizer k n) (reciprocalTowerPolynomial n (localParameter k)) = 0 :=
    (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa only [reciprocalTowerPolynomial, map_add, map_mul, map_pow,
    aeval_X, aeval_C, map_one] using hh

theorem firstUniformizer_ne_zero : firstUniformizer k n ≠ 0 := by
  intro hz
  have hh := firstUniformizer_equation k n
  have hq : q n ≠ 0 := by have := q_gt_one n; omega
  have hq₁ : q n - 1 ≠ 0 := by have := q_gt_one n; omega
  simp only [hz, zero_pow hq, zero_pow hq₁, zero_add, mul_one] at hh
  exact localParameter_ne_zero k ((algebraMap (LaurentSeries k) (FirstExtension k n)).injective
    (hh.trans (map_zero _).symm))

noncomputable def firstR : FirstExtension k n := (firstUniformizer k n)⁻¹

theorem firstR_ne_zero : firstR k n ≠ 0 := inv_ne_zero (firstUniformizer_ne_zero k n)

theorem firstR_adjoin_eq_top :
    IntermediateField.adjoin (LaurentSeries k) {firstR k n} = ⊤ := by
  apply top_unique
  have ht : firstUniformizer k n ∈ IntermediateField.adjoin (LaurentSeries k) {firstR k n} := by
    simpa only [firstR, inv_inv] using
      (IntermediateField.adjoin (LaurentSeries k) {firstR k n}).inv_mem
        (IntermediateField.mem_adjoin_simple_self (LaurentSeries k) (firstR k n))
  calc
    ⊤ = IntermediateField.adjoin (LaurentSeries k) {firstUniformizer k n} :=
      (IntermediateField.adjoin_root_eq_top _).symm
    _ ≤ _ := IntermediateField.adjoin_simple_le_iff.mpr ht

theorem firstR_minpoly_natDegree :
    (minpoly (LaurentSeries k) (firstR k n)).natDegree = q n := by
  have hh := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := LaurentSeries k) (firstR k n))
  rw [firstR_adjoin_eq_top, IntermediateField.finrank_top'] at hh
  exact hh.symm.trans (firstExtension_finrank k n)

noncomputable def firstPowerBasis : PowerBasis (LaurentSeries k) (FirstExtension k n) :=
  (IntermediateField.adjoin.powerBasis
    (Algebra.IsIntegral.isIntegral (R := LaurentSeries k) (firstR k n))).map
      ((IntermediateField.equivOfEq (firstR_adjoin_eq_top k n)).trans IntermediateField.topEquiv)

theorem firstPowerBasis_gen : (firstPowerBasis k n).gen = firstR k n := rfl

variable [CharP k 2]

instance firstExtension_charP : CharP (FirstExtension k n) 2 :=
  charP_of_injective_ringHom (algebraMap (LaurentSeries k) (FirstExtension k n)).injective 2

theorem firstR_equation :
    firstR k n ^ q n + firstR k n = algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) := by
  let t := firstUniformizer k n
  let u := algebraMap (LaurentSeries k) (FirstExtension k n) (localParameter k)
  have ht : t ≠ 0 := firstUniformizer_ne_zero k n
  have hu : u ≠ 0 := (map_ne_zero (algebraMap (LaurentSeries k) (FirstExtension k n))).mpr
    (localParameter_ne_zero k)
  have heq := firstUniformizer_equation k n
  change t ^ q n + u * (t ^ (q n - 1) + 1) = 0 at heq
  change t⁻¹ ^ q n + t⁻¹ = _
  rw [localS, map_inv₀]
  change t⁻¹ ^ q n + t⁻¹ = u⁻¹
  have hq : q n = (q n - 1) + 1 := by have := q_gt_one n; omega
  have hp : t ^ q n = t ^ (q n - 1) * t := by conv_lhs => rw [hq, pow_succ]
  have hh : u * (t ^ (q n - 1) + 1) = t ^ q n := (CharTwo.add_eq_zero.mp heq).symm
  apply mul_left_cancel₀ (pow_ne_zero (q n) ht)
  calc
    t ^ q n * (t⁻¹ ^ q n + t⁻¹) = 1 + t ^ (q n - 1) := by
      rw [mul_add, ← mul_pow, mul_inv_cancel₀ ht, one_pow, hp,
        mul_assoc, mul_inv_cancel₀ ht, mul_one]
    _ = t ^ q n * u⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (eq_div_iff hu).mpr (by simpa [mul_comm, add_comm] using hh)

theorem firstR_minpoly : minpoly (LaurentSeries k) (firstR k n) =
    additiveTowerPolynomial n (localS k) := by
  have hi := Algebra.IsIntegral.isIntegral (R := LaurentSeries k) (firstR k n)
  have he : aeval (firstR k n) (additiveTowerPolynomial n (localS k)) = 0 := by
    rw [additiveTowerPolynomial_aeval, firstR_equation, CharTwo.add_self_eq_zero]
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
    (additiveTowerPolynomial_monic n _) (minpoly.dvd _ _ he)
  rw [additiveTowerPolynomial_natDegree, firstR_minpoly_natDegree]

theorem additiveTowerPolynomial_irreducible : Irreducible (additiveTowerPolynomial n (localS k)) := by
  rw [← firstR_minpoly]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := LaurentSeries k) (firstR k n))

end Suzuki
