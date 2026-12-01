/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstCoordinateField
import Ree.OriginalLaurentFirstCoordinateComplete
import Ree.OriginalLaurentRecenterUnitValues
import Ree.OriginalLaurentRecenterDerivativeConstant
import Ree.DerivativeLiftIntegralCoefficients
import Ree.PhaseEvaluationRingHom

/- The integral Hensel polynomial in the unchanged degree-q first-coordinate
field, with a quantitative small constant and unit linear term. -/
noncomputable section
namespace Ree.LaurentTower
open Polynomial
set_option autoImplicit false

def originalFirstClusterS (n : ℕ) : firstField n :=
  ⟨originalClusterS n, originalClusterS_mem_firstField n⟩

def originalFirstClusterZeta (n : ℕ) (eta : (FiniteConstants n)ˣ) : firstField n :=
  ⟨originalClusterZeta n eta, originalClusterZeta_mem_firstField n eta⟩

def originalFirstRecenterPoint (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : firstField n :=
  ⟨originalClusterRecenterChartPoint n eta a,
    originalClusterRecenterChartPoint_mem_firstField n eta a⟩

def originalCriticalLiftPolynomial (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : (firstField n)[X] :=
  exactCenterLiftPolynomial n (originalFirstClusterS n) (originalFirstClusterZeta n eta)
    (originalFirstRecenterPoint n eta a)

theorem originalFirstClusterS_value_gt_one (n : ℕ) :
    1 < firstCoordinateValuation n (originalFirstClusterS n) := by
  change 1 < valuation n (originalClusterS n)
  rw [originalClusterS_value]
  exact (pole_value n).1

theorem originalFirstClusterS_ne_zero (n : ℕ) : originalFirstClusterS n ≠ 0 := by
  intro he
  have hv := originalFirstClusterS_value_gt_one n
  rw [he, map_zero] at hv
  exact (not_lt_of_ge zero_le_one) hv

theorem originalCriticalLiftPolynomial_coeff_zero_bound {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    firstCoordinateValuation n ((originalCriticalLiftPolynomial n eta a).coeff 0) ≤
      valuation n (coordinates n).R ^ h n /
        valuation n (originalClusterS n) ^ (2 * h n) := by
  rw [originalCriticalLiftPolynomial, exactCenterLiftPolynomial_coeff_zero]
  have hm : (descentPhase n (originalFirstClusterS n)).map (firstField n).subtype =
      descentPhase n (originalClusterS n) :=
    descentPhase_map (firstField n).subtype n (originalFirstClusterS n)
  have he : (firstField n).subtype ((descentPhase n (originalFirstClusterS n)).derivative.eval
      (originalFirstRecenterPoint n eta a)) =
      (descentPhase n (originalClusterS n)).derivative.eval
        (originalClusterRecenterChartPoint n eta a) := by
    rw [← eval_map_apply, ← derivative_map, hm]
    rfl
  change valuation n ((firstField n).subtype ((descentPhase n (originalFirstClusterS n)).derivative.eval
    (originalFirstRecenterPoint n eta a)) /
      originalClusterS n ^ (3 * h n + 1)) ≤ _
  rw [he]
  exact originalClusterRecenter_derivativeConstant_bound hn eta a

theorem originalCriticalLiftPolynomial_coeff_zero_small {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    firstCoordinateValuation n ((originalCriticalLiftPolynomial n eta a).coeff 0) < 1 := by
  apply lt_of_le_of_lt (originalCriticalLiftPolynomial_coeff_zero_bound hn eta a)
  have hs : valuation n (originalClusterS n) = valuation n (coordinates n).R ^ q n := by
    rw [originalClusterS_value, (R_value n).2]
  rw [hs, ← pow_mul]
  exact (div_lt_one₀ (pow_pos (zero_lt_one.trans (R_value n).1) _)).mpr
    (pow_lt_pow_right₀ (R_value n).1 (by
      have hq := q_ge_twentyseven hn
      have hh := h_pos n
      nlinarith))

theorem originalCriticalLiftPolynomial_coeff_one_value {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    firstCoordinateValuation n ((originalCriticalLiftPolynomial n eta a).coeff 1) = 1 := by
  rw [originalCriticalLiftPolynomial, exactCenterLiftPolynomial_coeff_one hn
    _ _ _ (originalFirstClusterS_ne_zero n)]
  change valuation n (originalClusterZeta n eta *
    originalClusterRecenterChartPoint n eta a ^ (m n - 2)) = 1
  rw [map_mul, map_pow, originalClusterZeta_value,
    originalClusterRecenterChartPoint_value, one_pow, mul_one]

theorem originalCriticalLiftPolynomial_integral {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalCriticalLiftPolynomial n eta a ∈
      Ladic.valuationPolynomialRing (firstCoordinateValuation n) := by
  let O := Ladic.valuationPolynomialRing (firstCoordinateValuation n)
  have hinc := exactCenterLiftPolynomial_increment_integral hn (firstCoordinateValuation n)
    (originalFirstClusterS n) (originalFirstClusterZeta n eta)
    (originalFirstRecenterPoint n eta a) (originalFirstClusterS_ne_zero n)
    (originalFirstClusterS_value_gt_one n).le
    (show firstCoordinateValuation n (originalFirstClusterZeta n eta) ≤ 1 from
      (originalClusterZeta_value n eta).le)
    (show firstCoordinateValuation n (originalFirstRecenterPoint n eta a) ≤ 1 from
      (originalClusterRecenterChartPoint_value n eta a).le)
  have hc := Ladic.valuationPolynomialRing_C (firstCoordinateValuation n)
    ((originalCriticalLiftPolynomial n eta a).coeff 0)
    (originalCriticalLiftPolynomial_coeff_zero_small hn eta a).le
  have hsum := O.add_mem hinc hc
  simpa only [originalCriticalLiftPolynomial, sub_add_cancel] using hsum

end Ree.LaurentTower
