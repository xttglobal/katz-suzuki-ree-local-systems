/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.LaurentScaling

/-! The coefficient formula for rescaling the Laurent-series field. We
first check that multiplying the coefficient of degree i by a^i is a ring
homomorphism, then identify it with the fraction-field construction.
-/

namespace Suzuki

variable (k : Type*) [Field k]

noncomputable def laurentCoefficientTwist (a : kˣ) (x : LaurentSeries k) : LaurentSeries k where
  coeff i := (a : k) ^ i * x.coeff i
  isPWO_support' := x.isPWO_support.mono (by
    intro i hi
    exact (mul_ne_zero_iff.mp hi).2)

theorem laurentCoefficientTwist_coeff (a : kˣ) (x : LaurentSeries k) (i : ℤ) :
    (laurentCoefficientTwist k a x).coeff i = (a : k) ^ i * x.coeff i := rfl

theorem laurentCoefficientTwist_support (a : kˣ) (x : LaurentSeries k) :
    (laurentCoefficientTwist k a x).support = x.support := by
  ext i
  change (a : k) ^ i * x.coeff i ≠ 0 ↔ x.coeff i ≠ 0
  exact ⟨fun hi => (mul_ne_zero_iff.mp hi).2, fun hi => mul_ne_zero (zpow_ne_zero i (Units.ne_zero a)) hi⟩

theorem laurentCoefficientTwist_mul (a : kˣ) (x y : LaurentSeries k) :
    laurentCoefficientTwist k a (x * y) = laurentCoefficientTwist k a x * laurentCoefficientTwist k a y := by
  classical
  ext i
  rw [laurentCoefficientTwist_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul]
  simp only [laurentCoefficientTwist_support]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have he : ij.1 + ij.2 = i := (Finset.mem_antidiagonal.mp hij).2.2
  rw [laurentCoefficientTwist_coeff, laurentCoefficientTwist_coeff, ← he, zpow_add₀ (Units.ne_zero a)]
  ring

noncomputable def laurentCoefficientTwistHom (a : kˣ) : LaurentSeries k →+* LaurentSeries k where
  toFun := laurentCoefficientTwist k a
  map_zero' := by ext i; simp [laurentCoefficientTwist_coeff]
  map_one' := by
    ext i
    simp only [laurentCoefficientTwist_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp_all
  map_add' x y := by ext i; simp [laurentCoefficientTwist_coeff, mul_add]
  map_mul' := laurentCoefficientTwist_mul k a

theorem laurentCoefficientTwist_series (a : kˣ) (f : PowerSeries k) :
    laurentCoefficientTwist k a (seriesInclusion k f) = seriesInclusion k (PowerSeries.rescale (a : k) f) := by
  ext i
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with j
    change (a : k) ^ (j : ℤ) * (HahnSeries.ofPowerSeries ℤ k f).coeff (j : ℤ) =
      (HahnSeries.ofPowerSeries ℤ k (PowerSeries.rescale (a : k) f)).coeff (j : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale, zpow_natCast]
  · change (a : k) ^ i * (HahnSeries.ofPowerSeries ℤ k f).coeff i =
      (HahnSeries.ofPowerSeries ℤ k (PowerSeries.rescale (a : k) f)).coeff i
    have hr : i ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
      rintro ⟨j, rfl⟩
      exact hi (Int.natCast_nonneg j)
    simp only [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_range hr, mul_zero]

theorem laurentCoefficientTwist_eq_scaling (a : kˣ) :
    laurentCoefficientTwistHom k a = (laurentScaling k a).toRingHom := by
  apply IsFractionRing.ringHom_ext (A := PowerSeries k)
  intro f
  change laurentCoefficientTwist k a (seriesInclusion k f) = laurentScaling k a (seriesInclusion k f)
  rw [laurentCoefficientTwist_series, laurentScaling_series]

theorem laurentScaling_coeff (a : kˣ) (x : LaurentSeries k) (i : ℤ) :
    (laurentScaling k a x).coeff i = (a : k) ^ i * x.coeff i := by
  have he := DFunLike.congr_fun (laurentCoefficientTwist_eq_scaling k a) x
  change laurentCoefficientTwist k a x = laurentScaling k a x at he
  rw [← he]
  rfl

theorem laurentScaling_support (a : kˣ) (x : LaurentSeries k) : (laurentScaling k a x).support = x.support := by
  ext i
  rw [HahnSeries.mem_support, HahnSeries.mem_support, laurentScaling_coeff]
  exact ⟨fun hi => (mul_ne_zero_iff.mp hi).2, fun hi => mul_ne_zero (zpow_ne_zero i (Units.ne_zero a)) hi⟩

end Suzuki
