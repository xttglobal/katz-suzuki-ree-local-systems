/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartLocalLength

/-! The prime of a rational source chart at coordinate c, obtained from
evaluation, and the local cotangent length at that explicit point. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

def rationalChartEval (Q : K[X]) (c : K) (hc : Q.eval c ≠ 0) : rationalChartRing Q →+* K :=
  IsLocalization.Away.lift Q (g := evalRingHom c) hc.isUnit

theorem rationalChartEval_polynomial (Q : K[X]) (c : K) (hc : Q.eval c ≠ 0) (P : K[X]) :
    rationalChartEval Q c hc (rationalChartPolynomialMap Q P) = P.eval c :=
  IsLocalization.Away.lift_eq _ _ _

def rationalChartPoint (Q : K[X]) (c : K) (hc : Q.eval c ≠ 0) :
    PrimeSpectrum (rationalChartRing Q) :=
  ⟨RingHom.ker (rationalChartEval Q c hc), RingHom.ker_isPrime _⟩

theorem rationalChartPoint_under (Q : K[X]) (c : K) (hc : Q.eval c ≠ 0) :
    (rationalChartPoint Q c hc).asIdeal.comap (rationalChartPolynomialMap Q).toRingHom =
      polynomialPointIdeal c := by
  apply Ideal.ext
  intro P
  change rationalChartEval Q c hc (rationalChartPolynomialMap Q P) = 0 ↔
    P ∈ Ideal.span {X - C c}
  rw [rationalChartEval_polynomial, ← Polynomial.ker_evalRingHom, RingHom.mem_ker]
  rfl

theorem rationalChartPointKaehler_length (P Q : K[X]) (c : K) (hc : Q.eval c ≠ 0)
    (hw : wronskian Q P ≠ 0) :
    Module.length (rationalChartLocalRing Q (rationalChartPoint Q c hc))
      (rationalChartLocalDifferentials P Q (rationalChartPoint Q c hc)) =
        ((wronskian Q P).rootMultiplicity c : ℕ∞) := by
  have hQ : Q ≠ 0 := by
    intro hz
    exact hc (by rw [hz, eval_zero])
  exact rationalChartLocalKaehler_length P Q hQ _ c (rationalChartPoint_under Q c hc) hw

end Ladic
