/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticChartField
import Ree.OriginalLaurentFirstCoordinateIntegralASRoot
import Ree.QuadraticChartPhaseNormalization
import Ree.PhaseEvaluationRingHom
import Mathlib.Algebra.CharP.Algebra

/- Coordinates and the defining quadratic identity. These depend only on
the constructed field and scale, before higher phase estimates. -/
noncomputable section
namespace Ree
open Polynomial
set_option autoImplicit false

theorem derivativePhaseRoot_map {K L : Type*} [Field K] [Field L]
    (phi : K →+* L) (n : ℕ) (s c : K)
    (hc : (descentPhase n s).derivative.IsRoot c) :
    (descentPhase n (phi s)).derivative.IsRoot (phi c) := by
  have hm : (descentPhase n s).derivative.map phi =
      (descentPhase n (phi s)).derivative :=
    (derivative_map (descentPhase n s) phi).symm.trans
      (congrArg Polynomial.derivative (descentPhase_map phi n s))
  exact hm ▸ hc.map

theorem mappedQuadraticScale_normalizes {K L : Type*} [Field K] [Field L]
    (phi : K →+* L) (s c : K) (b : L) (N M : ℕ) (hs : s ≠ 0) (hc : c ≠ 0)
    (hb : b ^ 2 = phi (-1 / (s ^ N * c ^ M))) :
    phi s ^ N * phi c ^ M * b ^ 2 = -1 := by
  have hs' := (_root_.map_ne_zero phi).mpr hs
  have hc' := (_root_.map_ne_zero phi).mpr hc
  rw [hb]
  simp only [map_div₀, map_neg, map_one, map_mul, map_pow]
  field_simp [hs', hc']

namespace LaurentTower

instance originalFirstCoordinate_infinite (n : ℕ) : Infinite (firstField n) :=
  Infinite.of_injective (firstCoordinateConstants n) (firstCoordinateConstants n).injective

instance originalQuadraticChartField_infinite {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Infinite (originalQuadraticChartField hn eta a) :=
  Infinite.of_injective (algebraMap (firstField n) (originalQuadraticChartField hn eta a))
    (algebraMap (firstField n) (originalQuadraticChartField hn eta a)).injective

instance (priority := 2000) originalQuadraticChartField_charP {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    CharP (originalQuadraticChartField hn eta a) 3 :=
  charP_of_injective_ringHom
    (algebraMap (firstField n) (originalQuadraticChartField hn eta a)).injective 3

def originalQuadraticChartS {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : originalQuadraticChartField hn eta a :=
  algebraMap (firstField n) (originalQuadraticChartField hn eta a) (originalFirstClusterS n)

def originalQuadraticChartCenter {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : originalQuadraticChartField hn eta a :=
  algebraMap (firstField n) (originalQuadraticChartField hn eta a) (originalExactCriticalCenter hn eta a)

def originalQuadraticChartPhase {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : (originalQuadraticChartField hn eta a)[X] :=
  quadraticChartPhase n (originalQuadraticChartS hn eta a) (originalQuadraticChartCenter hn eta a)
    (originalQuadraticChartScale hn eta a)

theorem originalQuadraticChartScale_normalizes {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartS hn eta a ^ (3 * h n + 2) *
      originalQuadraticChartCenter hn eta a ^ (m n - 2) *
      originalQuadraticChartScale hn eta a ^ 2 = -1 := by
  have hc : originalExactCriticalCenter hn eta a ≠ 0 := by
    intro hz
    have hv := originalExactCriticalCenter_value hn eta a
    rw [hz, map_zero] at hv
    exact zero_ne_one hv
  exact mappedQuadraticScale_normalizes
    (algebraMap (firstField n) (originalQuadraticChartField hn eta a))
    (originalFirstClusterS n) (originalExactCriticalCenter hn eta a)
    (originalQuadraticChartScale hn eta a) (3 * h n + 2) (m n - 2)
    (originalFirstClusterS_ne_zero n) hc (originalQuadraticChartScale_square hn eta a)

end LaurentTower
end Ree
