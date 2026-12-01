/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.LocalField
import Mathlib.RingTheory.Localization.FractionRing

/-! Rescaling the parameter of the Laurent-series field. The map is
obtained from power-series rescaling by the fraction-field universal
property, so it acts on all Laurent series.
-/

namespace Suzuki

variable (k : Type*) [Field k]

noncomputable def powerSeriesScaling (a : kˣ) : PowerSeries k ≃ₐ[k] PowerSeries k where
  __ := PowerSeries.rescale (a : k)
  invFun := PowerSeries.rescale (↑a⁻¹ : k)
  left_inv f := by simp [PowerSeries.rescale_rescale]
  right_inv f := by simp [PowerSeries.rescale_rescale]
  commutes' r := by
    change PowerSeries.rescale (a : k) (PowerSeries.C r) = PowerSeries.C r
    ext i
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs <;> simp_all

theorem powerSeriesScaling_apply (a : kˣ) (f : PowerSeries k) :
    powerSeriesScaling k a f = PowerSeries.rescale (a : k) f := rfl

theorem powerSeriesScaling_one : powerSeriesScaling k 1 = 1 := by
  ext f i
  simp [powerSeriesScaling_apply]

theorem powerSeriesScaling_mul (a b : kˣ) :
    powerSeriesScaling k (a * b) = powerSeriesScaling k a * powerSeriesScaling k b := by
  ext f i
  simp only [AlgEquiv.mul_apply, powerSeriesScaling_apply, PowerSeries.coeff_rescale, Units.val_mul, mul_pow]
  ring

noncomputable def laurentScaling (a : kˣ) : LaurentSeries k ≃ₐ[k] LaurentSeries k where
  __ := IsFractionRing.ringEquivOfRingEquiv (powerSeriesScaling k a).toRingEquiv
  commutes' r := by
    change IsFractionRing.ringEquivOfRingEquiv (powerSeriesScaling k a).toRingEquiv
      (algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C r)) =
      algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C r)
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change seriesInclusion k (powerSeriesScaling k a (algebraMap k (PowerSeries k) r)) = _
    rw [(powerSeriesScaling k a).commutes]
    rfl

theorem laurentScaling_series (a : kˣ) (f : PowerSeries k) :
    laurentScaling k a (seriesInclusion k f) = seriesInclusion k (PowerSeries.rescale (a : k) f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (powerSeriesScaling k a).toRingEquiv f

theorem laurentScaling_parameter (a : kˣ) :
    laurentScaling k a (localParameter k) = algebraMap k (LaurentSeries k) (a : k) * localParameter k := by
  rw [localParameter, laurentScaling_series, PowerSeries.rescale_X, map_mul]
  rfl

theorem laurentScaling_S (a : kˣ) :
    laurentScaling k a (localS k) = algebraMap k (LaurentSeries k) (↑a⁻¹ : k) * localS k := by
  rw [localS, map_inv₀, laurentScaling_parameter, mul_inv_rev]
  simp [mul_comm]

theorem laurentScaling_one : laurentScaling k 1 = 1 := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective (PowerSeries k) x
  change laurentScaling k 1 (seriesInclusion k f / seriesInclusion k g) = _
  simp [map_div₀, laurentScaling_series]
  rfl

theorem laurentScaling_mul (a b : kˣ) :
    laurentScaling k (a * b) = laurentScaling k a * laurentScaling k b := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective (PowerSeries k) x
  change laurentScaling k (a * b) (seriesInclusion k f / seriesInclusion k g) =
    laurentScaling k a (laurentScaling k b (seriesInclusion k f / seriesInclusion k g))
  simp [laurentScaling_series, PowerSeries.rescale_rescale, mul_comm]

noncomputable def laurentScalingHom : kˣ →* (LaurentSeries k ≃ₐ[k] LaurentSeries k) where
  toFun := laurentScaling k
  map_one' := laurentScaling_one k
  map_mul' := laurentScaling_mul k

theorem laurentScaling_injective : Function.Injective (laurentScaling k) := by
  intro a b hab
  have he := congrArg (fun f : LaurentSeries k ≃ₐ[k] LaurentSeries k => f (localParameter k)) hab
  rw [laurentScaling_parameter, laurentScaling_parameter] at he
  exact Units.ext ((algebraMap k (LaurentSeries k)).injective (mul_right_cancel₀ (localParameter_ne_zero k) he))

end Suzuki
