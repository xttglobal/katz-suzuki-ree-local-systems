/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittPhase
import Suzuki.CenterLabels

/-! Algebraic identification of the reduced scalar with the second stage of
the Suzuki tower. These statements concern the explicit approximate scalar.
-/

namespace Suzuki

variable {k : Type*} [CommRing k] [CharP k 2]

omit [CharP k 2] in
theorem twice_h_power_h (n : ℕ) (z : k) (hz : z ^ q n = z) :
    (z ^ (2 * h n)) ^ h n = z := by
  rw [← pow_mul, show 2 * h n * h n = q n by rw [q_eq]; ring, hz]

omit [CharP k 2] in
theorem twice_h_power_h_sq (n : ℕ) (z : k) (hz : z ^ q n = z) :
    (z ^ (2 * h n)) ^ (h n ^ 2) = z ^ h n := by
  rw [pow_two, pow_mul, twice_h_power_h n z hz]

/-- Ordinary AS reduction of the central phase of the explicit tower. -/
theorem central_phase_reduction (n : ℕ) (z R s : k)
    (hz : z ^ q n = z) (hR : R ^ q n + R = s) :
    W₂.secondClass (z * R ^ h n * s) =
      W₂.secondClass (z * R ^ (h n + 1) + z ^ (2 * h n) * R ^ (2 * h n + 1)) := by
  have hb : (z ^ (2 * h n) * R ^ (2 * h n + 1)) ^ h n = z * R ^ (q n + h n) := by
    rw [mul_pow, twice_h_power_h n z hz, ← pow_mul]
    congr 1
    congr 1
    rw [q_eq]
    ring
  have he : z * R ^ h n * s =
      (z ^ (2 * h n) * R ^ (2 * h n + 1)) ^ h n + z * R ^ (h n + 1) := by
    rw [hb, ← hR, pow_add, pow_add]
    ring
  rw [he, map_add, W₂.secondClass_pow_h, map_add, add_comm]

/-- The central phase is an explicit AS-Witt coboundary over the second
stage of the tower; its witness is the finite trace polynomial in `z*Z`. -/
theorem central_phase_coboundary (n : ℕ) (z R Z s : k)
    (hz : z ^ q n = z) (hZ : Z ^ q n + Z = R ^ h n * s) :
    W₂.pair 0 (z * R ^ h n * s) =
      W₂.artinSchreier (W₂.pair 0 (V n (z * Z))) := by
  rw [W₂.artinSchreier_pair]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    add_zero]
  congr 1
  rw [V_sq_add, mul_pow, hz, ← mul_add, hZ]
  ring

theorem central_phase_class_zero (n : ℕ) (z R Z s : k)
    (hz : z ^ q n = z) (hZ : Z ^ q n + Z = R ^ h n * s) :
    W₂.secondClass (z * R ^ h n * s) = 0 := by
  rw [W₂.secondClass_apply, central_phase_coboundary n z R Z s hz hZ,
    W₂.classMap_artinSchreier]

/-- The four Fourier monomials are exactly four Frobenius powers. -/
theorem fourier_scalar_four_powers (n : ℕ) (z R s : k)
    (hz : z ^ q n = z) (hR : R ^ q n + R = s) :
    s ^ h n * (s * z + (z * R + z ^ h n * R ^ (h n ^ 2))) =
      (z * R ^ (h n + 1)) ^ q n +
      (z ^ (2 * h n) * R ^ (2 * h n + 1)) ^ (h n ^ 2) +
      (z ^ (2 * h n) * R ^ (2 * h n + 1)) ^ h n +
      (z * R ^ (h n + 1)) ^ h n := by
  have hpow (a b : ℕ) : (R ^ a) ^ b = (R ^ b) ^ a := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  have hhh : (R ^ h n) ^ h n = R ^ (h n ^ 2) := by rw [← pow_mul, pow_two]
  have hhq : (R ^ h n) ^ (2 * h n) = R ^ q n := by
    rw [← pow_mul, show h n * (2 * h n) = q n by rw [q_eq]; ring]
  have hsq : (R ^ (h n ^ 2)) ^ (2 * h n) = (R ^ q n) ^ h n := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    rw [q_eq]
    ring
  rw [← hR, add_pow_h]
  simp only [mul_pow, hz, twice_h_power_h_sq n z hz, twice_h_power_h n z hz]
  rw [hpow (h n + 1) (q n), hpow (2 * h n + 1) (h n ^ 2),
    hpow (2 * h n + 1) (h n), hpow (h n + 1) (h n)]
  simp only [pow_add, pow_one, hhh, hhq, hsq]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- Exact cancellation of the full Fourier scalar in the AS-Witt quotient. -/
theorem fourier_scalar_class_zero (n : ℕ) (z R s : k)
    (hz : z ^ q n = z) (hR : R ^ q n + R = s) :
    W₂.secondClass
      (s ^ h n * (s * z + (z * R + z ^ h n * R ^ (h n ^ 2)))) = 0 := by
  rw [fourier_scalar_four_powers n z R s hz hR]
  simp only [map_add, W₂.secondClass_pow_q, W₂.secondClass_pow_h_sq, W₂.secondClass_pow_h]
  rw [← map_add, ← map_add, ← map_add]
  simp [add_left_comm, add_comm, CharTwo.add_self_eq_zero]

variable {n : ℕ} [Algebra (SuzukiField n) k]

/-- The exact reduced Witt scalar is the central character of `Z^q+Z=R^h*s`.
Here the finite-field coefficient is mapped into an arbitrary coefficient algebra. -/
theorem approximate_scalar_class (z : SuzukiField n) (hz : z ≠ 0) (R s : k)
    (hR : R ^ q n + R = s) :
    W₂.classMap (Q n
      (((algebraMap (SuzukiField n) k (z ^ e n)) * R) ^ q n +
       ((algebraMap (SuzukiField n) k (z ^ e n)) * R) ^ (h n ^ 2))) =
      W₂.secondClass ((algebraMap (SuzukiField n) k z) * R ^ h n * s) := by
  rw [Q_recentered_class,
    central_phase_reduction n (algebraMap (SuzukiField n) k z) R s (mapped_field_pow_q z) hR]
  congr 1
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow,
    residue_power_inverse n z hz, residue_power_twice_h n z hz, map_pow]

/-- Simultaneous triviality of every reduced approximate scalar over the
explicit second tower equation. -/
theorem approximate_scalar_class_zero (z : SuzukiField n) (hz : z ≠ 0) (R Z s : k)
    (hR : R ^ q n + R = s) (hZ : Z ^ q n + Z = R ^ h n * s) :
    W₂.classMap (Q n
      (((algebraMap (SuzukiField n) k (z ^ e n)) * R) ^ q n +
       ((algebraMap (SuzukiField n) k (z ^ e n)) * R) ^ (h n ^ 2))) = 0 := by
  rw [approximate_scalar_class z hz R s hR]
  exact central_phase_class_zero n _ R Z s (mapped_field_pow_q z) hZ

end Suzuki
