/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstCoordinateValuePowers
import Ree.OriginalLaurentQuadraticChartNontrivial
import Ladic.DiscreteValuationPowerNormalization

/-! A rank-one real normalization of the original quadratic chart
valuation. The sharp first and quadratic degrees supply all value
powers. Generic valuation arithmetic is specialized only after the
original Kummer equation and original coefficient values. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} (hn : 1 ≤ n) (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n)

def originalQuadraticValuePole : originalQuadraticChartField hn eta a :=
  originalQuadraticChartKummerRoot hn eta a /
    algebraMap (firstField n) (originalQuadraticChartField hn eta a)
      (originalFirstValueGenerator n) ^ ((q n - 1) / 2)

theorem originalQuadraticBaseGenerator_value_gt_one :
    1 < originalQuadraticChartValuation hn eta a
      (algebraMap (firstField n) (originalQuadraticChartField hn eta a)
        (originalFirstValueGenerator n)) := by
  simpa only [map_one] using
    (Valuation.HasExtension.val_map_lt_iff (firstCoordinateValuation n)
      (originalQuadraticChartValuation hn eta a) 1 (originalFirstValueGenerator n)).mpr
        (by simpa only [map_one] using originalFirstValueGenerator_value_gt_one n)

private theorem physicalPole_coordinate_value :
    originalQuadraticChartValuation hn eta a (originalQuadraticChartS hn eta a) =
      originalQuadraticChartValuation hn eta a
        (algebraMap (firstField n) (originalQuadraticChartField hn eta a)
          (originalFirstValueGenerator n)) ^ q n := by
  have h : firstCoordinateValuation n (originalFirstClusterS n) =
      firstCoordinateValuation n (originalFirstValueGenerator n) ^ q n :=
    (originalClusterS_value n).trans (R_value n).2.symm
  simpa only [originalQuadraticChartS] using
    Ladic.extendingValuation_value_power (originalQuadraticChartValuation hn eta a)
      (firstCoordinateValuation n) (originalFirstClusterS n) (originalFirstValueGenerator n) (q n) h

private theorem physicalKummer_coordinate_value :
    originalQuadraticChartValuation hn eta a (originalQuadraticChartKummerRoot hn eta a) ^ 2 =
      originalQuadraticChartValuation hn eta a
        (algebraMap (firstField n) (originalQuadraticChartField hn eta a)
          (originalFirstValueGenerator n)) ^ q n :=
  (Ladic.kummerSquare_valuation (originalQuadraticChartValuation hn eta a)
    (originalQuadraticChartKummerRoot hn eta a) (originalQuadraticChartS hn eta a)
    (originalQuadraticChartCenter hn eta a) (originalQuadraticChartKummerRoot_square hn eta a)
    (originalQuadraticChart_center_value hn eta a)).trans (physicalPole_coordinate_value hn eta a)

theorem originalQuadraticValuePole_squared_value :
    originalQuadraticChartValuation hn eta a (originalQuadraticValuePole hn eta a) ^ 2 =
      originalQuadraticChartValuation hn eta a
        (algebraMap (firstField n) (originalQuadraticChartField hn eta a)
          (originalFirstValueGenerator n)) :=
  Ladic.oddKummer_valuePole_square (originalQuadraticChartValuation hn eta a)
    (originalQuadraticChartKummerRoot hn eta a)
    (algebraMap (firstField n) (originalQuadraticChartField hn eta a) (originalFirstValueGenerator n))
    (q n) (odd_q n) (ne_of_gt (zero_lt_one.trans
      (originalQuadraticBaseGenerator_value_gt_one hn eta a))) (physicalKummer_coordinate_value hn eta a)

theorem originalQuadraticValuePole_value_gt_one :
    1 < originalQuadraticChartValuation hn eta a (originalQuadraticValuePole hn eta a) := by
  by_contra! hle
  have h := pow_le_one₀ (n := 2) zero_le hle
  rw [originalQuadraticValuePole_squared_value] at h
  exact not_le_of_gt (originalQuadraticBaseGenerator_value_gt_one hn eta a) h

theorem originalQuadraticValuePole_base_values (x : firstField n) (hx : x ≠ 0) :
    ∃ k : ℤ, originalQuadraticChartValuation hn eta a
        (algebraMap (firstField n) (originalQuadraticChartField hn eta a) x) =
      originalQuadraticChartValuation hn eta a (originalQuadraticValuePole hn eta a) ^ ((2 : ℤ) * k) :=
  Ladic.squareValuePole_base_values (originalQuadraticChartValuation hn eta a)
    (originalQuadraticValuePole hn eta a) (originalFirstValueGenerator n)
    (originalQuadraticValuePole_squared_value hn eta a)
    (Ladic.extendingValuation_value_powers (originalQuadraticChartValuation hn eta a)
      (firstCoordinateValuation n) (originalFirstValueGenerator n)
      (originalFirstCoordinate_value_exists_zpow n)) x hx

theorem originalQuadraticChart_value_exists_zpow
    (x : originalQuadraticChartField hn eta a) (hx : x ≠ 0) :
    ∃ k : ℤ, originalQuadraticChartValuation hn eta a x =
      originalQuadraticChartValuation hn eta a (originalQuadraticValuePole hn eta a) ^ k :=
  Ladic.valuation_powerBasis_exists_zpow (originalQuadraticChartValuation hn eta a)
    (originalQuadraticValuePole hn eta a) 2 (originalQuadraticValuePole_value_gt_one hn eta a)
    (originalQuadraticValuePole_base_values hn eta a)
    (originalQuadraticChartField_degree_two hn eta a).symm x hx

instance originalQuadraticChartValuation_discrete :
    (originalQuadraticChartValuation hn eta a).IsRankOneDiscrete :=
  Ladic.discreteValuationOfValuePowers (originalQuadraticChartValuation hn eta a)
    (originalQuadraticValuePole hn eta a) (originalQuadraticValuePole_value_gt_one hn eta a)
    (originalQuadraticChartValuationRing hn eta a).valuation_surjective
    (originalQuadraticChart_value_exists_zpow hn eta a)

def originalQuadraticValueUniformizer : originalQuadraticChartField hn eta a :=
  (originalQuadraticValuePole hn eta a)⁻¹

def originalQuadraticChartRealValuation : Valuation (originalQuadraticChartField hn eta a) NNReal :=
  Ladic.discreteRealValuation (originalQuadraticChartValuation hn eta a)

theorem originalQuadraticChartRealValuation_isEquiv :
    (originalQuadraticChartValuation hn eta a).IsEquiv (originalQuadraticChartRealValuation hn eta a) :=
  Ladic.discreteRealValuation_isEquiv (originalQuadraticChartValuation hn eta a)

theorem originalQuadraticChartRealValuation_strict (x : originalQuadraticChartField hn eta a) :
    originalQuadraticChartRealValuation hn eta a x < 1 ↔
      originalQuadraticChartValuation hn eta a x < 1 :=
  Ladic.discreteRealValuation_strict (originalQuadraticChartValuation hn eta a) x

theorem originalQuadraticChartRealValuation_subring :
    (originalQuadraticChartRealValuation hn eta a).valuationSubring =
      (originalQuadraticChartValuation hn eta a).valuationSubring :=
  Ladic.discreteRealValuation_subring (originalQuadraticChartValuation hn eta a)

end Ree.LaurentTower
