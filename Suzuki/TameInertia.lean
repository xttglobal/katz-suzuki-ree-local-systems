/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.LaurentValuations
import Suzuki.BorelExtension
import Suzuki.SecondInertia

/-! Every tame automorphism and every full Borel Galois automorphism
preserves the constructed valuation on the local tower.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

omit [CharP k 2] in
theorem firstTame_base_value (η : (SuzukiField n)ˣ) (x : LaurentSeries k) :
    firstValuation k n (firstTame k n c η (algebraMap (LaurentSeries k) (FirstExtension k n) x)) =
      firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) x) := by
  rw [firstTame_base]
  apply (Valuation.HasExtension.val_map_eq_iff
    (Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))) (firstValuation k n) _ _).mpr
  exact tameBase_value k n c η x

omit [CharP k 2] in
theorem firstTame_R_value (η : (SuzukiField n)ˣ) :
    firstValuation k n (firstTame k n c η (firstR k n)) = firstValuation k n (firstR k n) := by
  rw [firstTame_R, map_mul, firstValuation_constants k n c η (Units.ne_zero η), one_mul]

omit [CharP k 2] in
theorem firstTame_basisTerm_value (η : (SuzukiField n)ˣ) (x : FirstExtension k n) (i : Fin (firstPowerBasis k n).dim) :
    firstValuation k n (firstTame k n c η (firstBasisTerm k n x i)) = firstValuation k n (firstBasisTerm k n x i) := by
  simp only [firstBasisTerm, map_mul, map_pow, firstTame_base_value, firstTame_R_value]

theorem firstTame_value_le (η : (SuzukiField n)ˣ) (x : FirstExtension k n) :
    firstValuation k n (firstTame k n c η x) ≤ firstValuation k n x := by
  conv_lhs => rw [← firstBasis_sum k n x]
  rw [map_sum]
  apply (firstValuation k n).map_sum_le
  intro i _
  rw [firstTame_basisTerm_value]
  exact firstBasisTerm_value_le k n x i

theorem firstTame_value (η : (SuzukiField n)ˣ) (x : FirstExtension k n) :
    firstValuation k n (firstTame k n c η x) = firstValuation k n x := by
  apply le_antisymm (firstTame_value_le k n c η x)
  have he := firstTame_value_le k n c η⁻¹ (firstTame k n c η x)
  have hi : firstTame k n c η⁻¹ (firstTame k n c η x) = x := by
    change (firstTame k n c η⁻¹ * firstTame k n c η) x = x
    rw [← firstTame_mul, inv_mul_cancel, firstTame_one]
    rfl
  rwa [hi] at he

theorem secondTame_first (η : (SuzukiField n)ˣ) (x : FirstExtension k n) :
    secondTame k n c η (algebraMap (FirstExtension k n) (SecondExtension k n) x) =
      algebraMap (FirstExtension k n) (SecondExtension k n) (firstTame k n c η x) := secondTameHom_first k n c η x

theorem secondTame_first_value (η : (SuzukiField n)ˣ) (x : FirstExtension k n) :
    secondValuation k n (secondTame k n c η (algebraMap (FirstExtension k n) (SecondExtension k n) x)) =
      secondValuation k n (algebraMap (FirstExtension k n) (SecondExtension k n) x) := by
  rw [secondTame_first]
  apply (Valuation.HasExtension.val_map_eq_iff (firstValuation k n) (secondValuation k n) _ _).mpr
  exact firstTame_value k n c η x

theorem secondTame_S (η : (SuzukiField n)ˣ) :
    secondTame k n c η (secondS k n) = secondConstants k n c (η : SuzukiField n) * secondS k n := by
  rw [secondS, secondTame_base, tameBase_S, map_mul]
  rfl

theorem secondTame_S_value (η : (SuzukiField n)ˣ) :
    secondValuation k n (secondTame k n c η (secondS k n)) = secondValuation k n (secondS k n) := by
  rw [secondTame_S, map_mul, secondValuation_constants k n c η (Units.ne_zero η), one_mul]

theorem secondTame_R_value (η : (SuzukiField n)ˣ) :
    secondValuation k n (secondTame k n c η (secondR k n)) = secondValuation k n (secondR k n) := by
  rw [secondTame_R, map_mul, secondValuation_constants k n c η (Units.ne_zero η), one_mul]

theorem secondTame_Z_value (η : (SuzukiField n)ˣ) :
    secondValuation k n (secondTame k n c η (secondZ k n)) = secondValuation k n (secondZ k n) := by
  rw [secondTame_Z, map_mul, map_pow, secondValuation_constants k n c η (Units.ne_zero η), one_pow, one_mul]

theorem secondTame_A_value (η : (SuzukiField n)ˣ) :
    secondValuation k n (secondTame k n c η (secondAuxiliaryA k n)) = secondValuation k n (secondAuxiliaryA k n) := by
  apply valuation_additive_image_value (secondValuation k n) (secondTame k n c η).toRingHom n _ _ (secondAuxiliaryA_equation k n)
  · rw [map_mul, map_pow, ← secondValuation_R_pow, ← pow_add]
    exact one_lt_pow₀ (secondValuation_R_gt_one k n) (by have := q_gt_one n; omega)
  · change secondValuation k n (secondTame k n c η (secondR k n ^ (2 * h n) * secondS k n)) = _
    rw [map_mul, map_pow, map_mul, map_pow, secondTame_R_value, secondTame_S_value, map_mul, map_pow]

theorem secondTame_B_value (η : (SuzukiField n)ˣ) :
    secondValuation k n (secondTame k n c η (secondAuxiliaryB k n)) = secondValuation k n (secondAuxiliaryB k n) := by
  apply valuation_additive_image_value (secondValuation k n) (secondTame k n c η).toRingHom n _ _ (secondAuxiliaryB_equation k n)
  · rw [map_mul, map_pow, secondValuation_Z_twice_h, ← secondValuation_R_pow, ← pow_add]
    exact one_lt_pow₀ (secondValuation_R_gt_one k n) (by omega)
  · change secondValuation k n (secondTame k n c η (secondZ k n ^ (2 * h n) * secondS k n)) = _
    rw [map_mul, map_pow, map_mul, map_pow, secondTame_Z_value, secondTame_S_value, map_mul, map_pow]

theorem secondTame_uniformizer_value (η : (SuzukiField n)ˣ) :
    secondValuation k n (secondTame k n c η (secondUniformizer k n)) = secondValuation k n (secondUniformizer k n) := by
  rw [secondUniformizer, map_div₀, map_div₀, map_div₀, secondTame_A_value, secondTame_B_value]

theorem secondTame_linearTerm_value (η : (SuzukiField n)ˣ) (f : Fin (q n) → FirstExtension k n) (i : Fin (q n)) :
    secondValuation k n (secondTame k n c η (secondLinearTerm k n f i)) = secondValuation k n (secondLinearTerm k n f i) := by
  simp only [secondLinearTerm, map_mul, map_pow, secondTame_first_value, secondTame_uniformizer_value]

theorem secondTame_value_le (η : (SuzukiField n)ˣ) (x : SecondExtension k n) :
    secondValuation k n (secondTame k n c η x) ≤ secondValuation k n x := by
  conv_lhs => rw [← secondBasis_sum k n c x]
  rw [map_sum]
  apply (secondValuation k n).map_sum_le
  intro i _
  rw [secondTame_linearTerm_value]
  exact secondBasisTerm_value_le k n c x i

theorem secondTame_value (η : (SuzukiField n)ˣ) (x : SecondExtension k n) :
    secondValuation k n (secondTame k n c η x) = secondValuation k n x := by
  apply le_antisymm (secondTame_value_le k n c η x)
  have he := secondTame_value_le k n c η⁻¹ (secondTame k n c η x)
  have hi : secondTame k n c η⁻¹ (secondTame k n c η x) = x := by
    change (secondTame k n c η⁻¹ * secondTame k n c η) x = x
    rw [← secondTame_mul, inv_mul_cancel, secondTame_one]
    rfl
  rwa [hi] at he

theorem secondBorelHom_value (b : BorelGroup n) (x : SecondExtension k n) :
    secondValuation k n (secondBorelHom k n c b x) = secondValuation k n x := by
  rw [secondBorelHom_apply, AlgEquiv.mul_apply]
  change secondValuation k n (secondGaloisEquiv k n c b.left (secondTame k n c b.right⁻¹ x)) = _
  rw [secondAutomorphism_value k n c, secondTame_value]

theorem secondBorelAutomorphism_value (σ : SecondExtension k n ≃ₐ[TameBaseField k n c] SecondExtension k n) (x : SecondExtension k n) :
    secondValuation k n (σ x) = secondValuation k n x := by
  obtain ⟨b, rfl⟩ := (secondBorelGaloisEquiv k n c).surjective σ
  exact secondBorelHom_value k n c b x

theorem secondBorelAutomorphism_constants (σ : SecondExtension k n ≃ₐ[TameBaseField k n c] SecondExtension k n) (r : k) :
    σ (algebraMap k (SecondExtension k n) r) = algebraMap k (SecondExtension k n) r := by
  obtain ⟨b, rfl⟩ := (secondBorelGaloisEquiv k n c).surjective σ
  exact (secondBorelHom k n c b).commutes r

instance secondTameValuation_extends : (tameValuation k n c).HasExtension (secondValuation k n) where
  val_isEquiv_comap x y := by
    change tameValuation k n c x ≤ tameValuation k n c y ↔
      secondValuation k n (algebraMap (FirstExtension k n) (SecondExtension k n)
        (algebraMap (LaurentSeries k) (FirstExtension k n) (x : LaurentSeries k))) ≤
        secondValuation k n (algebraMap (FirstExtension k n) (SecondExtension k n)
          (algebraMap (LaurentSeries k) (FirstExtension k n) (y : LaurentSeries k)))
    rw [Valuation.HasExtension.val_map_le_iff (firstValuation k n) (secondValuation k n),
      Valuation.HasExtension.val_map_le_iff (Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ)))
      (firstValuation k n), tameValuation_coe_power, tameValuation_coe_power,
      pow_le_pow_iff_left₀ zero_le zero_le (by have := q_gt_one n; omega : q n - 1 ≠ 0)]

theorem secondValuation_tameParameter_uniformizer_pow :
    secondValuation k n (algebraMap (TameBaseField k n c) (SecondExtension k n) (tameQuotientParameter k n c)) =
      secondValuation k n (secondUniformizer k n) ^ (q n ^ 2 * (q n - 1)) := by
  change secondValuation k n (algebraMap (LaurentSeries k) (SecondExtension k n)
    (tameQuotientParameter k n c : LaurentSeries k)) = _
  rw [tameQuotientParameter_coe, map_pow, map_pow, secondValuation_parameter_uniformizer_pow, ← pow_mul]

end Suzuki
