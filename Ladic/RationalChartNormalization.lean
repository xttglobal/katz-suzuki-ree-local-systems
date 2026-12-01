/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartIntegral
public import Ladic.RationalChartFractionModel
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! When infinity is a pole, the entire rational source chart is the
integral closure of the target coordinate ring in the specified function
field. No finiteness or normalization hypothesis is left as input. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]
set_option backward.isDefEq.respectTransparency false

@[implicit_reducible] def rationalChartTargetFieldAlgebra (P Q : K[X]) (hQ : Q ≠ 0) :
    Algebra K[X] (RatFunc K) :=
  ((rationalChartToFunctionField Q hQ).comp
    (aeval (rationalChartCoordinate P Q)).toRingHom).toAlgebra

theorem rationalChart_normalization (P Q : K[X]) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) (hdeg : Q.natDegree < P.natDegree) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    letI := rationalChartFunctionFieldAlgebra Q hQ
    letI := rationalChartTargetFieldAlgebra P Q hQ
    IsIntegralClosure (rationalChartRing Q) K[X] (RatFunc K) := by
  have hd := rationalChart_dedekind Q hQ
  have hf := rationalChart_fractionRing Q hQ
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  letI := rationalChartFunctionFieldAlgebra Q hQ
  letI := rationalChartTargetFieldAlgebra P Q hQ
  letI : SMul K[X] (rationalChartRing Q) := Algebra.toSMul
  letI : SMul K[X] (RatFunc K) := Algebra.toSMul
  letI : SMul (rationalChartRing Q) (RatFunc K) := Algebra.toSMul
  letI : IsDedekindDomain (rationalChartRing Q) := hd
  letI : IsFractionRing (rationalChartRing Q) (RatFunc K) := hf
  letI : IsScalarTower K[X] (rationalChartRing Q) (RatFunc K) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Finite K[X] (rationalChartRing Q) := rationalChart_finite P Q hcop hdeg
  exact IsIntegralClosure.of_isIntegrallyClosed (rationalChartRing Q) K[X] (RatFunc K)

end Ladic
