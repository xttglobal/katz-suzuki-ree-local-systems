/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentCriticalLiftPolynomial
import Ladic.NonmonicSimpleRootValuation

/- Exact critical centres, constructed in the original first-coordinate
field with the full source quantitative approximation bound. -/
noncomputable section
namespace Ree.LaurentTower
open Polynomial
set_option autoImplicit false

theorem originalExactCriticalCenter_exists {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ∃ c : firstField n,
      (descentPhase n (originalFirstClusterS n)).derivative.eval c = 0 ∧
      firstCoordinateValuation n (c - originalFirstRecenterPoint n eta a) ≤
        valuation n (coordinates n).R ^ h n /
          valuation n (originalClusterS n) ^ (2 * h n + 1) := by
  let v := firstCoordinateValuation n
  let O := v.valuationSubring
  let P := originalCriticalLiftPolynomial n eta a
  obtain ⟨f, hf⟩ := originalCriticalLiftPolynomial_integral hn eta a
  have hfmap : f.map O.subtype = P := hf
  have hcoeff (i : ℕ) : ((f.coeff i : O) : firstField n) = P.coeff i := by
    rw [← hfmap, coeff_map]
    rfl
  have hc : v ((f.coeff 0 : O) : firstField n) < 1 := by
    rw [hcoeff]
    exact originalCriticalLiftPolynomial_coeff_zero_small hn eta a
  have ha : v ((f.coeff 1 : O) : firstField n) = 1 := by
    rw [hcoeff]
    exact originalCriticalLiftPolynomial_coeff_one_value hn eta a
  obtain ⟨x, hx, hxv⟩ := Ladic.nonmonicSimpleRoot_valuation v f hc ha
  let c : firstField n := originalFirstRecenterPoint n eta a +
    originalFirstClusterZeta n eta * (x : firstField n) / originalFirstClusterS n
  have hP : P.eval (x : firstField n) = 0 := by
    rw [← hfmap]
    exact (eval_map_apply O.subtype (p := f) x).trans
      (by simpa only [map_zero] using congrArg O.subtype hx)
  have hcentre : (descentPhase n (originalFirstClusterS n)).derivative.eval c = 0 := by
    dsimp only [P, originalCriticalLiftPolynomial] at hP
    rw [exactCenterLiftPolynomial_eval] at hP
    exact (div_eq_zero_iff.mp hP).resolve_right
      (pow_ne_zero _ (originalFirstClusterS_ne_zero n))
  have hdiff : c - originalFirstRecenterPoint n eta a =
      originalFirstClusterZeta n eta * (x : firstField n) / originalFirstClusterS n := by
    dsimp [c]
    ring
  refine ⟨c, hcentre, ?_⟩
  rw [hdiff, map_div₀, map_mul]
  have hzv : v (originalFirstClusterZeta n eta) = 1 := originalClusterZeta_value n eta
  have hsv : v (originalFirstClusterS n) = valuation n (originalClusterS n) := rfl
  rw [hzv, one_mul, hxv, hcoeff, hsv]
  have hb := originalCriticalLiftPolynomial_coeff_zero_bound hn eta a
  apply le_trans ((div_le_div_iff_of_pos_right
    (zero_lt_one.trans (originalFirstClusterS_value_gt_one n))).mpr hb)
  rw [div_div, pow_succ, hsv]

def originalExactCriticalCenter {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : firstField n :=
  Classical.choose (originalExactCriticalCenter_exists hn eta a)

theorem originalExactCriticalCenter_isRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    (descentPhase n (originalFirstClusterS n)).derivative.eval
      (originalExactCriticalCenter hn eta a) = 0 :=
  (Classical.choose_spec (originalExactCriticalCenter_exists hn eta a)).1

theorem originalExactCriticalCenter_distance {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    firstCoordinateValuation n
      (originalExactCriticalCenter hn eta a - originalFirstRecenterPoint n eta a) ≤
      valuation n (coordinates n).R ^ h n /
        valuation n (originalClusterS n) ^ (2 * h n + 1) :=
  (Classical.choose_spec (originalExactCriticalCenter_exists hn eta a)).2

end Ree.LaurentTower
