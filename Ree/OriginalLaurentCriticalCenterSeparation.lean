/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentExactCriticalCenterValues

/- Exact source centre separation: different residue clusters are
distance one, and different translates inside a cluster have distance 1/|s|. -/
namespace Ree.LaurentTower
set_option autoImplicit false

theorem valuation_preserves_center_distance {K G : Type*} [Field K]
    [LinearOrderedCommGroupWithZero G] (v : Valuation K G) (c d c0 d0 : K)
    (hc : v (c - c0) < v (c0 - d0)) (hd : v (d - d0) < v (c0 - d0)) :
    v (c - d) = v (c0 - d0) := by
  have he : c - d = (c0 - d0) + ((c - c0) - (d - d0)) := by ring
  rw [he]
  exact v.map_add_eq_of_lt_left (v.map_sub_lt hc hd)

theorem originalFiniteConstant_value_of_ne_zero (n : ℕ) (a : FiniteConstants n) (ha : a ≠ 0) :
    valuation n (constantEmbedding n a) = 1 := by
  apply (pow_eq_one_iff_of_nonneg (show 0 ≤ valuation n (constantEmbedding n a) from zero_le)
    (Nat.sub_pos_of_lt (q_gt_one n)).ne').mp
  have hpow : constantEmbedding n a ^ (q n - 1) = 1 := by
    simpa only [Units.val_mk0] using originalFiniteUnit_pow_q_sub_one n (Units.mk0 a ha)
  rw [← map_pow, hpow, map_one]

theorem originalClusterZeta_difference_value (n : ℕ) (eta theta : (FiniteConstants n)ˣ)
    (hne : eta ≠ theta) :
    valuation n (originalClusterZeta n eta - originalClusterZeta n theta) = 1 := by
  have ha : eta.val - theta.val ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (Units.ext he))
  rw [originalClusterZeta, originalClusterZeta, ← mul_sub, ← map_sub, map_mul,
    originalClusterNativeDelta_value, originalFiniteConstant_value_of_ne_zero n _ ha, mul_one]

theorem originalClusterR_difference_value (n : ℕ) (a b : FiniteConstants n) (hne : a ≠ b) :
    valuation n (originalClusterR n a - originalClusterR n b) = 1 := by
  have he : originalClusterR n a - originalClusterR n b =
      originalClusterNativeDelta n * (constantEmbedding n a - constantEmbedding n b) := by
    dsimp [originalClusterR]
    ring
  rw [he, ← map_sub, map_mul, originalClusterNativeDelta_value,
    originalFiniteConstant_value_of_ne_zero n _ (sub_ne_zero.mpr hne), mul_one]

theorem originalRecenter_sameCluster_difference_value (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a b : FiniteConstants n) (hne : a ≠ b) :
    valuation n (originalClusterRecenterChartPoint n eta a -
      originalClusterRecenterChartPoint n eta b) = 1 / valuation n (originalClusterS n) := by
  have he : originalClusterRecenterChartPoint n eta a - originalClusterRecenterChartPoint n eta b =
      originalClusterZeta n eta * (originalClusterR n a - originalClusterR n b) / originalClusterS n := by
    dsimp [originalClusterRecenterChartPoint, originalClusterFirstChartPoint,
      originalClusterExpansionParameter]
    ring
  rw [he, map_div₀, map_mul, originalClusterZeta_value,
    originalClusterR_difference_value n a b hne, one_mul]

theorem originalRecenter_clusterResidue_distance (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) :
    valuation n (originalClusterRecenterChartPoint n eta a - originalClusterZeta n eta) < 1 := by
  have he : originalClusterRecenterChartPoint n eta a - originalClusterZeta n eta =
      originalClusterZeta n eta * originalClusterExpansionParameter n a +
        originalClusterRecenterShift n eta := by
    dsimp [originalClusterRecenterChartPoint, originalClusterFirstChartPoint]
    ring
  rw [he]
  apply (valuation n).map_add_lt
  · rw [map_mul, originalClusterZeta_value, one_mul]
    exact originalClusterExpansionParameter_small n a
  · exact originalClusterRecenterShift_small n eta

theorem originalRecenter_differentCluster_difference_value (n : ℕ)
    (eta theta : (FiniteConstants n)ˣ) (a b : FiniteConstants n) (hne : eta ≠ theta) :
    valuation n (originalClusterRecenterChartPoint n eta a -
      originalClusterRecenterChartPoint n theta b) = 1 := by
  have hv := originalClusterZeta_difference_value n eta theta hne
  rw [← hv]
  apply valuation_preserves_center_distance
  · rw [hv]; exact originalRecenter_clusterResidue_distance n eta a
  · rw [hv]; exact originalRecenter_clusterResidue_distance n theta b

theorem originalExactCriticalCenter_distanceStrictPole {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    firstCoordinateValuation n (originalExactCriticalCenter hn eta a -
      originalFirstRecenterPoint n eta a) <
      1 / firstCoordinateValuation n (originalFirstClusterS n) := by
  apply lt_of_le_of_lt (originalExactCriticalCenter_distanceWeak hn eta a)
  have hs := originalFirstClusterS_value_gt_one n
  rw [one_div, one_div]
  exact (inv_lt_inv₀ (pow_pos (zero_lt_one.trans hs) _) (zero_lt_one.trans hs)).mpr
    (lt_self_pow₀ hs (by have := h_pos n; omega))

theorem originalExactCriticalCenter_sameCluster_difference_value {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a b : FiniteConstants n) (hne : a ≠ b) :
    firstCoordinateValuation n (originalExactCriticalCenter hn eta a -
      originalExactCriticalCenter hn eta b) = 1 / firstCoordinateValuation n (originalFirstClusterS n) := by
  have hv : firstCoordinateValuation n
      (originalFirstRecenterPoint n eta a - originalFirstRecenterPoint n eta b) =
      1 / firstCoordinateValuation n (originalFirstClusterS n) :=
    originalRecenter_sameCluster_difference_value n eta a b hne
  rw [← hv]
  apply valuation_preserves_center_distance
  · rw [hv]; exact originalExactCriticalCenter_distanceStrictPole hn eta a
  · rw [hv]; exact originalExactCriticalCenter_distanceStrictPole hn eta b

theorem originalExactCriticalCenter_differentCluster_difference_value {n : ℕ} (hn : 1 ≤ n)
    (eta theta : (FiniteConstants n)ˣ) (a b : FiniteConstants n) (hne : eta ≠ theta) :
    firstCoordinateValuation n (originalExactCriticalCenter hn eta a -
      originalExactCriticalCenter hn theta b) = 1 := by
  have hv : firstCoordinateValuation n
      (originalFirstRecenterPoint n eta a - originalFirstRecenterPoint n theta b) = 1 :=
    originalRecenter_differentCluster_difference_value n eta theta a b hne
  rw [← hv]
  apply valuation_preserves_center_distance
  · rw [hv]; exact originalExactCriticalCenter_small_distance hn eta a
  · rw [hv]; exact originalExactCriticalCenter_small_distance hn theta b

theorem originalExactCriticalCenter_pair_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun p : (FiniteConstants n)ˣ × FiniteConstants n =>
      originalExactCriticalCenter hn p.1 p.2) := by
  intro p r he
  change originalExactCriticalCenter hn p.1 p.2 = originalExactCriticalCenter hn r.1 r.2 at he
  have hzero : firstCoordinateValuation n (originalExactCriticalCenter hn p.1 p.2 -
      originalExactCriticalCenter hn r.1 r.2) = 0 := by rw [he, sub_self, map_zero]
  have heta : p.1 = r.1 := by
    by_contra hne
    rw [originalExactCriticalCenter_differentCluster_difference_value hn p.1 r.1 p.2 r.2 hne] at hzero
    exact one_ne_zero hzero
  have ha : p.2 = r.2 := by
    by_contra hne
    rw [heta, originalExactCriticalCenter_sameCluster_difference_value hn r.1 p.2 r.2 hne] at hzero
    exact (div_ne_zero one_ne_zero (ne_of_gt (zero_lt_one.trans
      (originalFirstClusterS_value_gt_one n)))) hzero
  exact Prod.ext heta ha

end Ree.LaurentTower
