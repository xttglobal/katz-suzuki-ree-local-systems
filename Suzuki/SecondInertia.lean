/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondResidue
import Suzuki.FirstInertia

/-! Every automorphism of the full second tower preserves its constructed
valuation and acts trivially on the quotient residue field.
-/

namespace Suzuki

theorem valuation_additive_image_value {L Γ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (σ : L →+* L) (n : ℕ) (x t : L)
    (he : x ^ q n + x = t) (ht : 1 < v t) (hσt : v (σ t) = v t) : v (σ x) = v x := by
  have he' : σ x ^ q n + σ x = σ t := by rw [← map_pow, ← map_add, he]
  have h₁ := valuation_additive_equation v n x t he ht
  have h₂ := valuation_additive_equation v n (σ x) (σ t) he' (by rw [hσt]; exact ht)
  apply (pow_left_inj₀ zero_le zero_le (by have := q_gt_one n; omega : q n ≠ 0)).mp
  rw [h₁.2, h₂.2, hσt]

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

omit [CharP k 2] in
theorem secondValuation_constants (a : SuzukiField n) (ha : a ≠ 0) :
    secondValuation k n (secondConstants k n c a) = 1 := by
  letI : Algebra (SuzukiField n) (SecondExtension k n) := (secondConstants k n c).toAlgebra
  exact FiniteField.valuation_algebraMap_eq_one (secondValuation k n) a ha

theorem secondTranslation_R_value (a b : SuzukiField n) :
    secondValuation k n (secondTranslation k n c a b (secondR k n)) = secondValuation k n (secondR k n) := by
  rw [secondTranslation_R]
  by_cases ha : a = 0
  · simp [ha]
  · apply (secondValuation k n).map_add_eq_of_lt_left
    rw [secondValuation_constants k n c a ha]
    exact secondValuation_R_gt_one k n

theorem secondTranslation_S (a b : SuzukiField n) :
    secondTranslation k n c a b (secondS k n) = secondS k n := (secondTranslation k n c a b).commutes (localS k)

theorem secondTranslation_Z_value (a b : SuzukiField n) :
    secondValuation k n (secondTranslation k n c a b (secondZ k n)) = secondValuation k n (secondZ k n) := by
  apply valuation_additive_image_value (secondValuation k n) (secondTranslation k n c a b).toRingHom n _ _
    (secondZ_equation k n)
  · rw [map_mul, map_pow, ← secondValuation_R_pow, ← pow_add]
    exact one_lt_pow₀ (secondValuation_R_gt_one k n) (by have := q_gt_one n; omega)
  · change secondValuation k n (secondTranslation k n c a b (secondR k n ^ h n * secondS k n)) = _
    rw [map_mul, map_pow, secondTranslation_S, map_mul, map_pow, secondTranslation_R_value, map_mul, map_pow]

theorem secondTranslation_A_value (a b : SuzukiField n) :
    secondValuation k n (secondTranslation k n c a b (secondAuxiliaryA k n)) = secondValuation k n (secondAuxiliaryA k n) := by
  apply valuation_additive_image_value (secondValuation k n) (secondTranslation k n c a b).toRingHom n _ _
    (secondAuxiliaryA_equation k n)
  · rw [map_mul, map_pow, ← secondValuation_R_pow, ← pow_add]
    exact one_lt_pow₀ (secondValuation_R_gt_one k n) (by have := q_gt_one n; omega)
  · change secondValuation k n (secondTranslation k n c a b (secondR k n ^ (2 * h n) * secondS k n)) = _
    rw [map_mul, map_pow, secondTranslation_S, map_mul, map_pow, secondTranslation_R_value, map_mul, map_pow]

theorem secondTranslation_B_value (a b : SuzukiField n) :
    secondValuation k n (secondTranslation k n c a b (secondAuxiliaryB k n)) = secondValuation k n (secondAuxiliaryB k n) := by
  apply valuation_additive_image_value (secondValuation k n) (secondTranslation k n c a b).toRingHom n _ _
    (secondAuxiliaryB_equation k n)
  · rw [map_mul, map_pow, secondValuation_Z_twice_h, ← secondValuation_R_pow, ← pow_add]
    exact one_lt_pow₀ (secondValuation_R_gt_one k n) (by omega)
  · change secondValuation k n (secondTranslation k n c a b (secondZ k n ^ (2 * h n) * secondS k n)) = _
    rw [map_mul, map_pow, secondTranslation_S, map_mul, map_pow, secondTranslation_Z_value, map_mul, map_pow]

theorem secondTranslation_uniformizer_value (a b : SuzukiField n) :
    secondValuation k n (secondTranslation k n c a b (secondUniformizer k n)) = secondValuation k n (secondUniformizer k n) := by
  rw [secondUniformizer, map_div₀, map_div₀, map_div₀, secondTranslation_A_value, secondTranslation_B_value]

theorem secondTranslation_first_value (a b : SuzukiField n) (x : FirstExtension k n) :
    secondValuation k n (secondTranslation k n c a b (algebraMap (FirstExtension k n) (SecondExtension k n) x)) =
      secondValuation k n (algebraMap (FirstExtension k n) (SecondExtension k n) x) := by
  rw [secondTranslation_first]
  apply (Valuation.HasExtension.val_map_eq_iff (firstValuation k n) (secondValuation k n) _ _).mpr
  exact firstTranslation_value k n c a x

theorem secondTranslation_linearTerm_value (a b : SuzukiField n) (f : Fin (q n) → FirstExtension k n) (i : Fin (q n)) :
    secondValuation k n (secondTranslation k n c a b (secondLinearTerm k n f i)) = secondValuation k n (secondLinearTerm k n f i) := by
  simp only [secondLinearTerm, map_mul, map_pow, secondTranslation_first_value, secondTranslation_uniformizer_value]

theorem secondTranslation_value_le (a b : SuzukiField n) (x : SecondExtension k n) :
    secondValuation k n (secondTranslation k n c a b x) ≤ secondValuation k n x := by
  conv_lhs => rw [← secondBasis_sum k n c x]
  rw [map_sum]
  apply (secondValuation k n).map_sum_le
  intro i _
  rw [secondTranslation_linearTerm_value]
  exact secondBasisTerm_value_le k n c x i

include c in
theorem secondAutomorphism_value_le (σ : SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n) (x : SecondExtension k n) :
    secondValuation k n (σ x) ≤ secondValuation k n x := by
  obtain ⟨g, rfl⟩ := (secondGaloisEquiv k n c).surjective σ
  exact secondTranslation_value_le k n c g⁻¹.a g⁻¹.b x

include c in
theorem secondAutomorphism_value (σ : SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n) (x : SecondExtension k n) :
    secondValuation k n (σ x) = secondValuation k n x := by
  apply le_antisymm (secondAutomorphism_value_le k n c σ x)
  simpa only [AlgEquiv.symm_apply_apply] using secondAutomorphism_value_le k n c σ.symm (σ x)

noncomputable def secondIntegralAutomorphism
    (σ : SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n) : secondValuationRing k n ≃+* secondValuationRing k n where
  toFun x := ⟨σ x, ((secondValuationRing k n).valuation_le_one_iff _).mp (by
    change secondValuation k n (σ x) ≤ 1
    rw [secondAutomorphism_value k n c]
    exact (secondValuationRing k n).valuation_le_one x)⟩
  invFun x := ⟨σ.symm x, ((secondValuationRing k n).valuation_le_one_iff _).mp (by
    change secondValuation k n (σ.symm x) ≤ 1
    rw [secondAutomorphism_value k n c]
    exact (secondValuationRing k n).valuation_le_one x)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul σ (x : SecondExtension k n) (y : SecondExtension k n))
  map_add' x y := Subtype.ext (map_add σ (x : SecondExtension k n) (y : SecondExtension k n))

theorem secondAutomorphism_residue (σ : SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n)
    (x : secondValuationRing k n) :
    IsLocalRing.residue (secondValuationRing k n) (secondIntegralAutomorphism k n c σ x) =
      IsLocalRing.residue (secondValuationRing k n) x := by
  obtain ⟨a, ha⟩ := secondValuation_residue_exists k n c x ((secondValuationRing k n).valuation_le_one x)
  have hσa : σ (algebraMap k (SecondExtension k n) a) = algebraMap k (SecondExtension k n) a :=
    σ.commutes (algebraMap k (LaurentSeries k) a)
  have hσ : secondValuation k n (σ x - algebraMap k (SecondExtension k n) a) < 1 := by
    rw [← hσa, ← map_sub, secondAutomorphism_value k n c]
    exact ha
  have hdiff : secondValuation k n (σ x - x) < 1 := by
    have hh := (secondValuation k n).map_sub_lt hσ ha
    simpa only [sub_sub_sub_cancel_right] using hh
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact ((secondValuationRing k n).valuation_lt_one_iff _).mpr hdiff

end Suzuki
