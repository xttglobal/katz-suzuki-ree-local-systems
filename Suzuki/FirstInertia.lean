/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstResidue

/-! Valuation and residue action of the first Galois group. In particular,
nonidentity translations move the uniformizer by exactly its squared value.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)
include c

theorem firstTranslation_R_value (a : SuzukiField n) :
    firstValuation k n (firstTranslation k n c a (firstR k n)) = firstValuation k n (firstR k n) := by
  rw [firstTranslation_R]
  by_cases ha : a = 0
  · simp [ha]
  · apply (firstValuation k n).map_add_eq_of_lt_left
    rw [firstValuation_constants k n c a ha]
    exact firstValuation_R_gt_one k n

theorem firstTranslation_basisTerm_value (a : SuzukiField n) (x : FirstExtension k n)
    (i : Fin (firstPowerBasis k n).dim) :
    firstValuation k n (firstTranslation k n c a (firstBasisTerm k n x i)) =
      firstValuation k n (firstBasisTerm k n x i) := by
  simp only [firstBasisTerm, map_mul, map_pow, AlgEquiv.commutes, firstTranslation_R_value]

theorem firstTranslation_value_le (a : SuzukiField n) (x : FirstExtension k n) :
    firstValuation k n (firstTranslation k n c a x) ≤ firstValuation k n x := by
  conv_lhs => rw [← firstBasis_sum k n x]
  rw [map_sum]
  apply (firstValuation k n).map_sum_le
  intro i _
  rw [firstTranslation_basisTerm_value]
  exact firstBasisTerm_value_le k n x i

theorem firstTranslation_value (a : SuzukiField n) (x : FirstExtension k n) :
    firstValuation k n (firstTranslation k n c a x) = firstValuation k n x := by
  apply le_antisymm (firstTranslation_value_le k n c a x)
  have hh := firstTranslation_value_le k n c a (firstTranslation k n c a x)
  have hi : firstTranslation k n c a (firstTranslation k n c a x) = x := by
    change (firstTranslation k n c a * firstTranslation k n c a) x = x
    rw [← firstTranslation_add, CharTwo.add_self_eq_zero, firstTranslation_zero]
    rfl
  rwa [hi] at hh

theorem firstAutomorphism_value (σ : FirstExtension k n ≃ₐ[LaurentSeries k] FirstExtension k n)
    (x : FirstExtension k n) : firstValuation k n (σ x) = firstValuation k n x := by
  obtain ⟨a, rfl⟩ := (firstTranslationGroupHom_bijective k n c).surjective σ
  exact firstTranslation_value k n c a.toAdd x

noncomputable def firstIntegralAutomorphism
    (σ : FirstExtension k n ≃ₐ[LaurentSeries k] FirstExtension k n) :
    firstValuationRing k n ≃+* firstValuationRing k n where
  toFun x := ⟨σ x, ((firstValuationRing k n).valuation_le_one_iff _).mp (by
    change firstValuation k n (σ x) ≤ 1
    rw [firstAutomorphism_value k n c]
    exact (firstValuationRing k n).valuation_le_one x)⟩
  invFun x := ⟨σ.symm x, ((firstValuationRing k n).valuation_le_one_iff _).mp (by
    change firstValuation k n (σ.symm x) ≤ 1
    rw [firstAutomorphism_value k n c]
    exact (firstValuationRing k n).valuation_le_one x)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul σ (x : FirstExtension k n) (y : FirstExtension k n))
  map_add' x y := Subtype.ext (map_add σ (x : FirstExtension k n) (y : FirstExtension k n))

theorem firstAutomorphism_residue
    (σ : FirstExtension k n ≃ₐ[LaurentSeries k] FirstExtension k n) (x : firstValuationRing k n) :
    IsLocalRing.residue (firstValuationRing k n) (firstIntegralAutomorphism k n c σ x) =
      IsLocalRing.residue (firstValuationRing k n) x := by
  obtain ⟨a, ha⟩ := firstValuation_residue_exists k n x ((firstValuationRing k n).valuation_le_one x)
  have hσa : σ (firstIntegralMap k n (PowerSeries.C a)) = firstIntegralMap k n (PowerSeries.C a) :=
    σ.commutes _
  have hσ : firstValuation k n (σ x - firstIntegralMap k n (PowerSeries.C a)) < 1 := by
    rw [← hσa, ← map_sub, firstAutomorphism_value k n c]
    exact ha
  have hdiff : firstValuation k n (σ x - x) < 1 := by
    have hh := (firstValuation k n).map_sub_lt hσ ha
    simpa only [sub_sub_sub_cancel_right] using hh
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact ((firstValuationRing k n).valuation_lt_one_iff _).mpr hdiff

theorem firstTranslation_uniformizer_difference (a : SuzukiField n) (ha : a ≠ 0) :
    firstValuation k n (firstTranslation k n c a (firstUniformizer k n) - firstUniformizer k n) =
      firstValuation k n (firstUniformizer k n) ^ 2 := by
  have ht : firstUniformizer k n = (firstR k n)⁻¹ := by rw [firstR, inv_inv]
  have hR := firstR_ne_zero k n
  have hRa : firstR k n + firstConstants k n c a ≠ 0 := by
    rw [← firstTranslation_R]
    exact (map_ne_zero _).mpr hR
  have heq : firstTranslation k n c a (firstUniformizer k n) - firstUniformizer k n =
      firstConstants k n c a * (firstR k n + firstConstants k n c a)⁻¹ * (firstR k n)⁻¹ := by
    rw [ht, map_inv₀, firstTranslation_R, CharTwo.sub_eq_add]
    field_simp [hR, hRa]
    ring_nf
    simp [CharTwo.two_eq_zero]
  rw [heq, map_mul, map_mul, map_inv₀, map_inv₀, firstValuation_constants k n c a ha,
    one_mul, ← firstTranslation_R, firstTranslation_R_value, firstValuation_uniformizer_value, pow_two]

end Suzuki
