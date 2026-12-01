/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstNonlinearScalar
import Suzuki.WittStationaryAlgebra
import Suzuki.FirstCenterSplitting

/-! A bounded change of center preserves the full stationary scalar when
the center polynomial is integral. This applies to every constructed
exact center and controls the complete phase, including its Fourier term.
-/

namespace Suzuki

variable {K Γ : Type*} [Field K] [CharP K 2] [LinearOrderedCommGroupWithZero Γ]

theorem valuation_bounded_scalarInputError (v : Valuation K Γ) (n : ℕ) (s a d : K)
    (hs : 1 < v s) (ha : v a ≤ 1) (hd : v d ≤ 1) :
    v (scalarInputError n s a d) ≤ (v s ^ (2 * h n - 1))⁻¹ := by
  have hspos : 0 < v s := lt_trans zero_lt_one hs
  have hs₀ : s ≠ 0 := v.ne_zero_iff.mp hspos.ne'
  have hds : v (d / s) ≤ (v s)⁻¹ := by
    rw [map_div₀, div_eq_mul_inv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (zero_le : 0 ≤ (v s)⁻¹)
  have hds₁ : v (d / s) ≤ 1 := hds.trans ((inv_le_one₀ hspos).mpr hs.le)
  rw [scalarInputError_eq n s a d hs₀, map_mul]
  calc
    _ ≤ v s * v (d / s) ^ (2 * h n) := mul_le_mul_of_nonneg_left (valuation_binomial_gap v n a (d / s) ha hds₁) zero_le
    _ ≤ v s * ((v s)⁻¹) ^ (2 * h n) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hds _) zero_le
    _ = (v s ^ (2 * h n - 1))⁻¹ := by
      conv_lhs => rw [show 2 * h n = (2 * h n - 1) + 1 by have := h_pos n; omega, pow_succ]
      rw [mul_left_comm, mul_inv_cancel₀ hspos.ne', mul_one, inv_pow]

variable (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ)

theorem first_Q_small_error_class (hn : 1 ≤ n) (y t : FirstExtension k n)
    (g : (firstValuationRing k n).ValueGroup) (hg : 1 ≤ g) (hy : firstValuation k n y ≤ g)
    (hsmall : firstValuation k n t * g ^ h n ≤ 1) :
    W₂.classMap (Q n (y + t)) = W₂.classMap (Q n y) := by
  have ht : firstValuation k n t ≤ 1 := by
    apply le_trans _ hsmall
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hg (n := h n))
      (zero_le : 0 ≤ firstValuation k n t)
  have hprod : firstValuation k n t * g ^ (h n - 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (Nat.sub_le _ _)) zero_le).trans hsmall
  rw [first_Q_perturbation_class k n hn y t g hg hy ht hprod]
  have hz : W₂.secondClass (y ^ h n * t) = 0 := by
    apply first_pair_class_zero k n 0 _ (by simp)
    rw [map_mul, map_pow, mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hy _) zero_le).trans hsmall
  rw [hz, add_zero]

theorem first_phase_bounded_shift (hn : 1 ≤ n) (s a d : FirstExtension k n)
    (hs : 1 < firstValuation k n s) (ha : firstValuation k n a ≤ 1) (hd : firstValuation k n d ≤ 1)
    (hcenter : firstValuation k n ((centerPolynomial n s).eval a) ≤ 1) :
    W₂.classMap (localPhase n s (a + d / s)) = W₂.classMap (localPhase n s a) := by
  let v := firstValuation k n
  let y := s * a ^ e n
  let b := a ^ (e n - 1) * d
  let t := scalarInputError n s a d
  let p := y * b + y * frobeniusSum n (b ^ 2) + b * frobeniusSum n (y ^ 2)
  have hspos : 0 < v s := lt_trans zero_lt_one hs
  have hs₀ : s ≠ 0 := v.ne_zero_iff.mp hspos.ne'
  have hy : v y ≤ v s := by
    dsimp only [y]
    rw [map_mul, map_pow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le ha (n := e n)) (zero_le : 0 ≤ v s)
  have hb : v b ≤ 1 := by
    dsimp only [b]
    rw [map_mul, map_pow]
    simpa only [one_mul] using mul_le_mul' (pow_le_one₀ zero_le ha (n := e n - 1)) hd
  have hsmall : v t * v s ^ h n ≤ 1 := by
    have he := valuation_bounded_scalarInputError v n s a d hs ha hd
    apply (mul_le_mul_of_nonneg_right he zero_le).trans
    rw [mul_comm, ← div_eq_mul_inv, div_le_one₀ (pow_pos hspos _)]
    exact pow_le_pow_right₀ hs.le (by have := h_pos n; omega)
  have he : s * (a + d / s) ^ e n = (y + b) + t := by dsimp [y, b, t, scalarInputError, scalarLinearInput]; ring
  have hQ : W₂.classMap (Q n (s * (a + d / s) ^ e n)) = W₂.classMap (Q n y) + W₂.secondClass p := by
    rw [he, first_Q_small_error_class k n hn (y + b) t (v s) hs.le (v.map_add_le hy (hb.trans hs.le)) hsmall,
      Q_polarization, map_add, map_add, first_Q_class_zero k n b hb, add_zero]
    rfl
  have hF : s ^ (h n + 1) * (a + d / s) = s ^ (h n + 1) * a + s ^ h n * d := by
    rw [pow_succ]
    field_simp
  have hzero : W₂.secondClass p + W₂.secondClass (s ^ h n * d) = 0 := by
    rw [← map_add]
    change W₂.secondClass (y * b + y * frobeniusSum n (b ^ 2) + b * frobeniusSum n (y ^ 2) + s ^ h n * d) = 0
    dsimp only [y, b]
    rw [secondClass_stationary_center]
    apply first_pair_class_zero k n 0 _ (by simp)
    rw [map_mul, map_pow]
    simpa only [one_mul] using mul_le_mul' hcenter (pow_le_one₀ zero_le hd (n := h n))
  rw [localPhase, localPhase, map_add, map_add, hQ, hF]
  change (W₂.classMap (Q n y) + W₂.secondClass p) +
    W₂.secondClass (s ^ (h n + 1) * a + s ^ h n * d) =
      W₂.classMap (Q n y) + W₂.secondClass (s ^ (h n + 1) * a)
  rw [map_add W₂.secondClass (s ^ (h n + 1) * a) (s ^ h n * d)]
  calc
    _ = (W₂.classMap (Q n y) + W₂.secondClass (s ^ (h n + 1) * a)) +
        (W₂.secondClass p + W₂.secondClass (s ^ h n * d)) := by abel
    _ = _ := by rw [hzero, add_zero]

end Suzuki
