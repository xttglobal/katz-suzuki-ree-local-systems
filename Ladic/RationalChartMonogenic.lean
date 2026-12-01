/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartFunctionField
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-! Coprime rational charts are generated over their target polynomial
ring by the source coordinate. This statement is about the entire
localized affine chart, not one branch localization. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

theorem rationalChart_source_fraction (Q : K[X]) (z : rationalChartRing Q) :
    ∃ (n : ℕ) (p : K[X]), z = rationalChartPolynomialMap Q p * rationalChartInverse Q ^ n := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj Q z
  refine ⟨n, p, ?_⟩
  calc
    z = z * (rationalChartPolynomialMap Q Q * rationalChartInverse Q) ^ n := by
      rw [rationalChart_inverse, one_pow, mul_one]
    _ = (z * rationalChartPolynomialMap Q Q ^ n) * rationalChartInverse Q ^ n := by
      rw [mul_pow, mul_assoc]
    _ = rationalChartPolynomialMap Q p * rationalChartInverse Q ^ n := by
      rw [show z * rationalChartPolynomialMap Q Q ^ n = rationalChartPolynomialMap Q p from hp]

theorem rationalChart_adjoin_source (P Q : K[X]) (hcop : IsCoprime P Q) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    Algebra.adjoin K[X] ({rationalChartPolynomialMap Q X} : Set (rationalChartRing Q)) = ⊤ := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  letI : SMul K[X] (rationalChartRing Q) := Algebra.toSMul
  letI : IsScalarTower K K[X] (rationalChartRing Q) :=
    IsScalarTower.of_algebraMap_eq
      (fun a => ((aeval (rationalChartCoordinate P Q)).commutes a).symm)
  let S := Algebra.adjoin K[X] ({rationalChartPolynomialMap Q X} : Set (rationalChartRing Q))
  have hpoly (p : K[X]) : rationalChartPolynomialMap Q p ∈ S := by
    have h := Polynomial.aeval_mem_adjoin_singleton
      (x := rationalChartPolynomialMap Q X) (p := p.map (algebraMap K K[X]))
    have he : (aeval (rationalChartPolynomialMap Q X) : K[X] →ₐ[K] rationalChartRing Q) =
        rationalChartPolynomialMap Q := by
      apply Polynomial.algHom_ext
      simp
    simpa only [aeval_map_algebraMap, he] using h
  have hu : rationalChartCoordinate P Q ∈ S := by
    have h := S.algebraMap_mem (X : K[X])
    change (aeval (rationalChartCoordinate P Q)) X ∈ S at h
    rwa [aeval_X] at h
  obtain ⟨a, b, hab⟩ := hcop
  have hi : rationalChartInverse Q =
      rationalChartPolynomialMap Q a * rationalChartCoordinate P Q + rationalChartPolynomialMap Q b := by
    have h := congrArg (rationalChartPolynomialMap Q) hab
    simp only [map_add, map_mul, map_one] at h
    calc
      rationalChartInverse Q =
          (rationalChartPolynomialMap Q a * rationalChartPolynomialMap Q P +
            rationalChartPolynomialMap Q b * rationalChartPolynomialMap Q Q) * rationalChartInverse Q := by
        rw [h, one_mul]
      _ = _ := by
        simp only [rationalChartCoordinate, add_mul, mul_assoc, rationalChart_inverse, mul_one]
  have hinv : rationalChartInverse Q ∈ S := by
    rw [hi]
    exact S.add_mem (S.mul_mem (hpoly a) hu) (hpoly b)
  apply top_unique
  intro z _
  obtain ⟨n, p, rfl⟩ := rationalChart_source_fraction Q z
  exact S.mul_mem (hpoly p) (S.pow_mem hinv n)

end Ladic
