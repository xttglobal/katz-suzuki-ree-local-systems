/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PolynomialRelativeKaehler
public import Ladic.RationalKaehlerDerivative
public import Mathlib.RingTheory.Localization.Away.Basic

/-! The rational map P/Q on the source open set Q ≠ 0. The relative
Kähler module over the target polynomial coordinate is the quotient by
P'Q−PQ'. Source and target polynomial algebra structures are kept distinct. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial

variable {K : Type*} [CommRing K]

abbrev rationalChartRing (Q : K[X]) := Localization.Away Q

def rationalChartPolynomialMap (Q : K[X]) : K[X] →ₐ[K] rationalChartRing Q :=
  IsScalarTower.toAlgHom K K[X] (rationalChartRing Q)

def rationalChartInverse (Q : K[X]) : rationalChartRing Q :=
  IsLocalization.Away.invSelf Q

theorem rationalChart_inverse (Q : K[X]) :
    rationalChartPolynomialMap Q Q * rationalChartInverse Q = 1 :=
  IsLocalization.Away.mul_invSelf Q

def rationalChartCoordinate (P Q : K[X]) : rationalChartRing Q :=
  rationalChartPolynomialMap Q P * rationalChartInverse Q

def rationalChartAbsoluteBasis (Q : K[X]) :
    Ω[rationalChartRing Q⁄K] ≃ₗ[rationalChartRing Q] rationalChartRing Q :=
  letI := Algebra.FormallyEtale.of_isLocalization
    (Rₘ := rationalChartRing Q) (Submonoid.powers Q)
  polynomialEtaleDifferentialEquiv K (rationalChartRing Q)

theorem rationalChartAbsoluteBasis_D_polynomial (Q P : K[X]) :
    rationalChartAbsoluteBasis Q
      (KaehlerDifferential.D K (rationalChartRing Q) (rationalChartPolynomialMap Q P)) =
      rationalChartPolynomialMap Q P.derivative := by
  letI := Algebra.FormallyEtale.of_isLocalization
    (Rₘ := rationalChartRing Q) (Submonoid.powers Q)
  exact polynomialEtaleDifferentialEquiv_D K (rationalChartRing Q) P

theorem rationalChartAbsoluteBasis_D_coordinate (P Q : K[X]) :
    rationalChartAbsoluteBasis Q
      (KaehlerDifferential.D K (rationalChartRing Q) (rationalChartCoordinate P Q)) =
      rationalChartPolynomialMap Q (wronskian Q P) * rationalChartInverse Q ^ 2 := by
  let d := (rationalChartAbsoluteBasis Q).toLinearMap.compDer
    (KaehlerDifferential.D K (rationalChartRing Q))
  have hd (p : K[X]) : d (rationalChartPolynomialMap Q p) =
      rationalChartPolynomialMap Q p.derivative :=
    rationalChartAbsoluteBasis_D_polynomial Q p
  have hi : rationalChartInverse Q * rationalChartPolynomialMap Q Q = 1 := by
    rw [mul_comm, rationalChart_inverse]
  have hdI := d.leibniz_of_mul_eq_one hi
  change d (rationalChartPolynomialMap Q P * rationalChartInverse Q) = _
  rw [d.leibniz, hdI, hd, hd]
  simp only [smul_eq_mul, wronskian, map_sub, map_mul]
  calc
    _ = (rationalChartPolynomialMap Q Q * rationalChartInverse Q) *
        rationalChartInverse Q * rationalChartPolynomialMap Q P.derivative -
        rationalChartPolynomialMap Q Q.derivative * rationalChartPolynomialMap Q P *
          rationalChartInverse Q ^ 2 := by
      rw [rationalChart_inverse]
      ring
    _ = _ := by ring

abbrev rationalChartTargetAlgebra (P Q : K[X]) : Algebra K[X] (rationalChartRing Q) :=
  (aeval (rationalChartCoordinate P Q)).toRingHom.toAlgebra

def rationalChartKaehlerEquiv (P Q : K[X]) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    Ω[rationalChartRing Q⁄K[X]] ≃ₗ[rationalChartRing Q]
      rationalChartRing Q ⧸ Ideal.span {rationalChartPolynomialMap Q (wronskian Q P)} := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  letI : Module K (rationalChartRing Q) := Algebra.toModule
  letI : SMul K[X] (rationalChartRing Q) := Algebra.toSMul
  letI : SMul K (rationalChartRing Q) := Algebra.toSMul
  letI : IsScalarTower K K[X] (rationalChartRing Q) :=
    IsScalarTower.of_algebraMap_eq
      (fun a => ((aeval (rationalChartCoordinate P Q)).commutes a).symm)
  have hj : polynomialParameterJacobian K (rationalChartRing Q) (rationalChartAbsoluteBasis Q) =
      rationalChartPolynomialMap Q (wronskian Q P) * rationalChartInverse Q ^ 2 := by
    change rationalChartAbsoluteBasis Q
      (KaehlerDifferential.D K (rationalChartRing Q)
        (aeval (rationalChartCoordinate P Q) X)) = _
    rw [aeval_X]
    exact rationalChartAbsoluteBasis_D_coordinate P Q
  have hi : IsUnit (rationalChartInverse Q) :=
    IsUnit.of_mul_eq_one_right _ (rationalChart_inverse Q)
  have hI : Ideal.span
      {polynomialParameterJacobian K (rationalChartRing Q) (rationalChartAbsoluteBasis Q)} =
      Ideal.span {rationalChartPolynomialMap Q (wronskian Q P)} := by
    rw [hj]
    exact Ideal.span_singleton_mul_right_unit (hi.pow 2) _
  rw [← hI]
  exact relativePolynomialKaehlerEquiv K (rationalChartRing Q) (rationalChartAbsoluteBasis Q)

theorem rationalChartKaehler_annihilator (P Q : K[X]) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    Module.annihilator (rationalChartRing Q) Ω[rationalChartRing Q⁄K[X]] =
      Ideal.span {rationalChartPolynomialMap Q (wronskian Q P)} := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  rw [(rationalChartKaehlerEquiv P Q).annihilator_eq, Ideal.annihilator_quotient]

theorem rationalChart_formallyUnramified_iff (P Q : K[X]) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    Algebra.FormallyUnramified K[X] (rationalChartRing Q) ↔
      IsUnit (rationalChartPolynomialMap Q (wronskian Q P)) := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  rw [Algebra.formallyUnramified_iff,
    ← Module.annihilator_eq_top_iff (R := rationalChartRing Q)
      (M := Ω[rationalChartRing Q⁄K[X]]),
    rationalChartKaehler_annihilator, Ideal.span_singleton_eq_top]

end Ladic
