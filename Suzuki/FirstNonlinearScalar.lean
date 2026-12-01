/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstScalarOffset
import Suzuki.ValuedWittPolarization

/-! The full nonlinear input at the approximate center has the same
AS-Witt class as the linearized input. Thus the complete approximate
stationary phase is the Suzuki central character.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

local notation "s₁" => algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)
local notation "v₁" => firstValuation k n
local notation "R₁" => firstR k n

theorem first_scalarLinearInput_eq (z : SuzukiField n) (hz : z ≠ 0) :
    scalarLinearInput n s₁ (firstConstants k n c z) (firstApproximateOffset k n c z) =
      (firstConstants k n c (z ^ e n) * R₁) ^ q n +
        (firstConstants k n c (z ^ e n) * R₁) ^ (h n ^ 2) := by
  rw [firstApproximateOffset, scalarLinearInput_offset n s₁ (firstConstants k n c z) R₁
    ((_root_.map_ne_zero _).mpr hz) (by rw [← map_pow, field_pow_q]) (firstR_equation k n), map_pow]

theorem first_scalarLinearInput_class_zero (z : SuzukiField n) (hz : z ≠ 0) :
    W₂.secondClass (scalarLinearInput n s₁ (firstConstants k n c z) (firstApproximateOffset k n c z)) = 0 := by
  rw [first_scalarLinearInput_eq k n c z hz, map_add, W₂.secondClass_pow_q, W₂.secondClass_pow_h_sq,
    W₂.secondClass_add_self]

variable [IsAlgClosed k]

theorem first_Q_approximate_input_class (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0) :
    W₂.classMap (Q n (s₁ * firstApproximateCenter k n c z ^ e n)) =
      W₂.classMap (Q n ((firstConstants k n c (z ^ e n) * R₁) ^ q n +
        (firstConstants k n c (z ^ e n) * R₁) ^ (h n ^ 2))) := by
  let y := scalarLinearInput n s₁ (firstConstants k n c z) (firstApproximateOffset k n c z)
  let t := scalarInputError n s₁ (firstConstants k n c z) (firstApproximateOffset k n c z)
  have hts : v₁ (firstApproximateOffset k n c z / s₁) ^ 2 = (v₁ s₁)⁻¹ := by
    simpa only [firstApproximateCenter, approximateCenter, firstApproximateOffset, add_sub_cancel_left] using
      firstValuation_approximate_center_distance_sq k n hn c z hz
  have ht₀ : v₁ (firstApproximateOffset k n c z / s₁) ≤ 1 := by
    simpa only [firstApproximateCenter, approximateCenter, firstApproximateOffset, add_sub_cancel_left] using
      (firstValuation_approximate_center_distance_lt_one k n hn c z hz).le
  have htbound : v₁ t ≤ (v₁ s₁ ^ (h n - 1))⁻¹ := valuation_scalarInputError_bound v₁ n s₁
    (firstConstants k n c z) (firstApproximateOffset k n c z) (firstValuation_s_gt_one k n)
    (firstValuation_constants k n c z hz).le ht₀ hts
  have hpositive : 0 < v₁ s₁ ^ (h n - 1) := pow_pos (lt_trans zero_lt_one (firstValuation_s_gt_one k n)) _
  have ht : v₁ t ≤ 1 := htbound.trans ((inv_le_one₀ hpositive).mpr
    (one_le_pow₀ (firstValuation_s_gt_one k n).le))
  have hprod : v₁ t * v₁ s₁ ^ (h n - 1) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right htbound zero_le).trans_eq
    exact inv_mul_cancel₀ hpositive.ne'
  have hy : v₁ y ≤ v₁ s₁ := valuation_scalarLinearInput_le v₁ n s₁ (firstConstants k n c z)
    (firstApproximateOffset k n c z) (firstValuation_s_gt_one k n).le (firstValuation_constants k n c z hz).le
    (firstValuation_offset_sq k n hn c z hz)
  have he : s₁ * firstApproximateCenter k n c z ^ e n = y + t := by
    change s₁ * (firstConstants k n c z + firstApproximateOffset k n c z / s₁) ^ e n = _
    dsimp [y, t, scalarInputError]
    ring
  rw [he, first_Q_perturbation_class k n hn y t (v₁ s₁) (firstValuation_s_gt_one k n).le hy ht hprod]
  have hclass : W₂.secondClass (y ^ h n * t) = W₂.secondClass y :=
    first_secondClass_eq_of_integral_difference k n _ _ (first_scalar_polar_difference_integral k n c hn z hz)
  rw [hclass, first_scalarLinearInput_class_zero k n c z hz, add_zero]
  dsimp only [y]
  rw [first_scalarLinearInput_eq k n c z hz]

theorem first_approximate_phase_class (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0) :
    W₂.classMap (localPhase n s₁ (firstApproximateCenter k n c z)) =
      W₂.secondClass (firstConstants k n c z * R₁ ^ h n * s₁) := by
  rw [localPhase, map_add, first_Q_approximate_input_class k n c hn z hz]
  have hs : s₁ ≠ 0 := (v₁).ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one (firstValuation_s_gt_one k n)))
  have hf : W₂.classMap (W₂.pair 0 (s₁ ^ (h n + 1) * firstApproximateCenter k n c z)) = 0 :=
    approximateCenter_fourier_class_zero n s₁ (firstConstants k n c z) R₁ hs
      (by rw [← map_pow, field_pow_q]) (firstR_equation k n)
  rw [hf, add_zero]
  letI : Algebra (SuzukiField n) (FirstExtension k n) := (firstConstants k n c).toAlgebra
  exact approximate_scalar_class z hz R₁ s₁ (firstR_equation k n)

theorem geometric_approximate_phase_class (n : ℕ) (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0) :
    W₂.classMap (localPhase n
      (algebraMap (LaurentSeries GeometricConstants) (FirstExtension GeometricConstants n) (localS GeometricConstants))
      (firstApproximateCenter GeometricConstants n (geometricFiniteEmbedding n) z)) =
      W₂.secondClass (firstConstants GeometricConstants n (geometricFiniteEmbedding n) z *
        firstR GeometricConstants n ^ h n *
          algebraMap (LaurentSeries GeometricConstants) (FirstExtension GeometricConstants n) (localS GeometricConstants)) :=
  first_approximate_phase_class GeometricConstants n (geometricFiniteEmbedding n) hn z hz

end Suzuki
