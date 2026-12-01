/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartMonogenic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! When infinity is a pole of a coprime rational coordinate P/Q,
the entire affine source chart is finite over its target coordinate.
The integrality is proved by its explicit monic relation. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

def rationalChartRelation (P Q : K[X]) : Polynomial K[X] :=
  P.map (algebraMap K K[X]) - C (X : K[X]) * Q.map (algebraMap K K[X])

theorem rationalChartRelation_leadingCoeff (P Q : K[X]) (hdeg : Q.natDegree < P.natDegree) :
    (rationalChartRelation P Q).leadingCoeff = C P.leadingCoeff := by
  have hp : (P.map (algebraMap K K[X])).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective C_injective P
  have hq : (Q.map (algebraMap K K[X])).natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective C_injective Q
  have hd : (C (X : K[X]) * Q.map (algebraMap K K[X])).degree <
      (P.map (algebraMap K K[X])).degree :=
    degree_lt_degree ((natDegree_C_mul_le _ _).trans_lt (by simpa only [hp, hq] using hdeg))
  rw [rationalChartRelation, leadingCoeff_sub_of_degree_lt hd]
  exact leadingCoeff_map_of_injective (f := algebraMap K K[X]) C_injective P

theorem rationalChartRelation_aeval (P Q : K[X]) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    aeval (rationalChartPolynomialMap Q X) (rationalChartRelation P Q) = 0 := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  letI : SMul K[X] (rationalChartRing Q) := Algebra.toSMul
  letI : IsScalarTower K K[X] (rationalChartRing Q) :=
    IsScalarTower.of_algebraMap_eq
      (fun a => ((aeval (rationalChartCoordinate P Q)).commutes a).symm)
  have he : (aeval (rationalChartPolynomialMap Q X) : K[X] →ₐ[K] rationalChartRing Q) =
      rationalChartPolynomialMap Q := by
    apply Polynomial.algHom_ext
    simp
  have hu : algebraMap K[X] (rationalChartRing Q) X = rationalChartCoordinate P Q := aeval_X _
  simp only [rationalChartRelation, aeval_sub, aeval_mul, aeval_C, aeval_map_algebraMap, he, hu]
  apply sub_eq_zero.mpr
  simp only [rationalChartCoordinate]
  rw [mul_assoc, mul_comm (rationalChartInverse Q), rationalChart_inverse, mul_one]

theorem rationalChart_source_integral (P Q : K[X]) (hdeg : Q.natDegree < P.natDegree) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    IsIntegral K[X] (rationalChartPolynomialMap Q X) := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  have hp : P ≠ 0 := by intro h; simp only [h, natDegree_zero] at hdeg; omega
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  let f := C (C P.leadingCoeff⁻¹) * rationalChartRelation P Q
  refine ⟨f, ?_, ?_⟩
  · apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [rationalChartRelation_leadingCoeff P Q hdeg, ← map_mul, inv_mul_cancel₀ hl, map_one]
  · change aeval (rationalChartPolynomialMap Q X) f = 0
    simp only [f, aeval_mul, rationalChartRelation_aeval, mul_zero]

theorem rationalChart_finite (P Q : K[X]) (hcop : IsCoprime P Q)
    (hdeg : Q.natDegree < P.natDegree) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    Module.Finite K[X] (rationalChartRing Q) := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  let S := Algebra.adjoin K[X] ({rationalChartPolynomialMap Q X} : Set (rationalChartRing Q))
  letI : Module.Finite K[X] S :=
    Algebra.finite_adjoin_simple_of_isIntegral (rationalChart_source_integral P Q hdeg)
  apply Module.Finite.of_surjective S.val.toLinearMap
  intro z
  exact ⟨⟨z, by rw [show S = ⊤ from rationalChart_adjoin_source P Q hcop]; trivial⟩, rfl⟩

end Ladic
