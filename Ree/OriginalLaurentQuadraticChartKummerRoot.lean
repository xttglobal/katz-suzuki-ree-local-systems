/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticChartCoordinates

/- The same quadratic extension contains sqrt(s*c). Changing the chart
scale from b to -b changes this Kummer root's sign. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

theorem quadraticKummerScale_square {K : Type*} [Field K]
    (s c b i : K) (N M r t : ℕ) (hr : r * 2 = N + 1) (ht : t * 2 = M + 1)
    (hi : i ^ 2 = -1) (hb : s ^ N * c ^ M * b ^ 2 = -1) :
    (i * b * s ^ r * c ^ t) ^ 2 = s * c := by
  simp only [mul_pow, ← pow_mul, hi, hr, ht, pow_succ s N, pow_succ c M]
  linear_combination -s * c * hb

theorem quadraticChartKummer_exponents (n : ℕ) :
    ((3 * h n + 3) / 2) * 2 = (3 * h n + 2) + 1 ∧
      ((m n - 1) / 2) * 2 = (m n - 2) + 1 := by
  have hh : Odd (3 * h n) := by
    have he : 3 * h n = 3 ^ (n + 1) := by rw [h, pow_succ]; ring
    rw [he]
    exact Odd.pow (by decide)
  have he : Odd (e n) := by
    obtain ⟨j, hj⟩ := odd_q n
    obtain ⟨k, hk⟩ := hh
    have ha := e_add n
    have hp := e_pos n
    refine ⟨j - k, ?_⟩
    omega
  have hN : Odd (3 * h n + 2) := hh.add_even (by decide)
  have hm : Odd (m n) := by rw [m]; exact he.mul hN
  have hmpos : 3 ≤ m n := by
    have hp := e_pos n
    have hhp := h_pos n
    unfold m
    nlinarith
  obtain ⟨j, hj⟩ := hh
  obtain ⟨k, hk⟩ := hm
  omega

def originalQuadraticChartSqrtMinusOne (n : ℕ) : firstField n :=
  firstCoordinateConstants n (Classical.choose
    (IsAlgClosed.exists_pow_nat_eq (-1 : Constants n) (by decide : 0 < (2 : ℕ))))

theorem originalQuadraticChartSqrtMinusOne_square (n : ℕ) :
    originalQuadraticChartSqrtMinusOne n ^ 2 = -1 := by
  have he := Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (-1 : Constants n) (by decide : 0 < (2 : ℕ)))
  rw [originalQuadraticChartSqrtMinusOne, ← map_pow, he, map_neg, map_one]

def originalQuadraticChartKummerRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : originalQuadraticChartField hn eta a :=
  algebraMap (firstField n) (originalQuadraticChartField hn eta a) (originalQuadraticChartSqrtMinusOne n) *
    originalQuadraticChartScale hn eta a * originalQuadraticChartS hn eta a ^ ((3 * h n + 3) / 2) *
      originalQuadraticChartCenter hn eta a ^ ((m n - 1) / 2)

theorem originalQuadraticChartKummerRoot_square {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartKummerRoot hn eta a ^ 2 =
      originalQuadraticChartS hn eta a * originalQuadraticChartCenter hn eta a := by
  let phi : firstField n →+* originalQuadraticChartField hn eta a :=
    algebraMap (firstField n) (originalQuadraticChartField hn eta a)
  have hi : phi (originalQuadraticChartSqrtMinusOne n) ^ 2 = -1 :=
    (phi.map_pow (originalQuadraticChartSqrtMinusOne n) 2).symm.trans
      ((congrArg phi (originalQuadraticChartSqrtMinusOne_square n)).trans
        ((phi.map_neg 1).trans (congrArg Neg.neg phi.map_one)))
  obtain ⟨hNs, hMs⟩ := quadraticChartKummer_exponents n
  dsimp only [originalQuadraticChartKummerRoot]
  exact quadraticKummerScale_square (originalQuadraticChartS hn eta a)
    (originalQuadraticChartCenter hn eta a) (originalQuadraticChartScale hn eta a)
    (phi (originalQuadraticChartSqrtMinusOne n)) (3 * h n + 2) (m n - 2)
    ((3 * h n + 3) / 2) ((m n - 1) / 2) hNs hMs hi
    (originalQuadraticChartScale_normalizes hn eta a)

theorem originalQuadraticChartKummerRoot_scaleNeg {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    algebraMap (firstField n) (originalQuadraticChartField hn eta a) (originalQuadraticChartSqrtMinusOne n) *
      (-originalQuadraticChartScale hn eta a) * originalQuadraticChartS hn eta a ^ ((3 * h n + 3) / 2) *
        originalQuadraticChartCenter hn eta a ^ ((m n - 1) / 2) =
      -originalQuadraticChartKummerRoot hn eta a := by
  dsimp only [originalQuadraticChartKummerRoot]
  ring

end Ree.LaurentTower
