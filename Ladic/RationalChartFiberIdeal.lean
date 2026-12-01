/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartPoints
public import Ladic.RationalFiberPolynomial

/-! The image of the target point ideal is the fiber-polynomial ideal
in the rational source chart and its local ring. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

theorem rationalChartEval_coordinate (P Q : K[X]) (c : K) (hc : Q.eval c ≠ 0) :
    rationalChartEval Q c hc (rationalChartCoordinate P Q) = P.eval c / Q.eval c := by
  have hi := congrArg (rationalChartEval Q c hc) (rationalChart_inverse Q)
  simp only [map_mul, rationalChartEval_polynomial, map_one] at hi
  rw [rationalChartCoordinate, map_mul, rationalChartEval_polynomial, eq_div_iff hc]
  calc
    _ = P.eval c * (Q.eval c * rationalChartEval Q c hc (rationalChartInverse Q)) := by ring
    _ = _ := by rw [hi, mul_one]

theorem rationalChartEval_comp_target (P Q : K[X]) (c : K) (hc : Q.eval c ≠ 0) :
    (rationalChartEval Q c hc).comp (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom =
      evalRingHom (P.eval c / Q.eval c) := by
  apply Polynomial.ringHom_ext
  · intro a
    change rationalChartEval Q c hc ((aeval (rationalChartCoordinate P Q)) (C a)) = _
    rw [aeval_C]
    change rationalChartEval Q c hc (rationalChartPolynomialMap Q (C a)) = _
    rw [rationalChartEval_polynomial]
    simp
  · change rationalChartEval Q c hc ((aeval (rationalChartCoordinate P Q)) X) = _
    rw [aeval_X, rationalChartEval_coordinate]
    simp

theorem rationalChartPoint_target (P Q : K[X]) (c : K) (hc : Q.eval c ≠ 0) :
    (rationalChartPoint Q c hc).asIdeal.comap
      (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom =
        polynomialPointIdeal (P.eval c / Q.eval c) := by
  change RingHom.ker ((rationalChartEval Q c hc).comp
    (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom) = _
  rw [rationalChartEval_comp_target, Polynomial.ker_evalRingHom]
  rfl

theorem rationalChart_fiber_generator (P Q : K[X]) (c : K) :
    (aeval (R := K) (rationalChartCoordinate P Q)) (X - C (P.eval c / Q.eval c)) =
      rationalChartPolynomialMap Q (rationalFiberPolynomial P Q c) * rationalChartInverse Q := by
  rw [map_sub, aeval_X, aeval_C]
  have hC : algebraMap K (rationalChartRing Q) (P.eval c / Q.eval c) =
      rationalChartPolynomialMap Q (C (P.eval c / Q.eval c)) :=
    ((rationalChartPolynomialMap Q).commutes _).symm
  rw [hC, rationalFiberPolynomial, map_sub, map_mul, sub_mul, mul_assoc,
    rationalChart_inverse, mul_one]
  rfl

theorem rationalChart_fiber_ideal (P Q : K[X]) (c : K) :
    (polynomialPointIdeal (P.eval c / Q.eval c)).map
      (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom =
        Ideal.span {rationalChartPolynomialMap Q (rationalFiberPolynomial P Q c)} := by
  rw [polynomialPointIdeal, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, rationalChart_fiber_generator]
  have hi : IsUnit (rationalChartInverse Q) :=
    IsUnit.of_mul_eq_one_right (rationalChartPolynomialMap Q Q)
      (rationalChart_inverse Q)
  exact Ideal.span_singleton_mul_right_unit hi _

theorem rationalChart_local_fiber_ideal (P Q : K[X]) (c : K)
    (p : PrimeSpectrum (rationalChartRing Q)) :
    (polynomialPointIdeal (P.eval c / Q.eval c)).map
      ((algebraMap (rationalChartRing Q) (rationalChartLocalRing Q p)).comp
        (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom) =
      Ideal.span {rationalChartLocalPolynomialMap Q p (rationalFiberPolynomial P Q c)} := by
  rw [← Ideal.map_map, rationalChart_fiber_ideal, Ideal.map_span, Set.image_singleton]
  rfl

end Ladic
