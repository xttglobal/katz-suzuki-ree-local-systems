/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartFunctionField
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-! The whole rational source chart has the specified rational function
field, and is a Dedekind domain. These statements concern its source
polynomial algebra, before installing a target coordinate algebra. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]
set_option backward.isDefEq.respectTransparency false

def rationalChartFunctionFieldAlgebra (Q : K[X]) (hQ : Q ≠ 0) :
    Algebra (rationalChartRing Q) (RatFunc K) :=
  (rationalChartToFunctionField Q hQ).toAlgebra

theorem rationalChart_functionField_tower (Q : K[X]) (hQ : Q ≠ 0) :
    letI := rationalChartFunctionFieldAlgebra Q hQ
    IsScalarTower K[X] (rationalChartRing Q) (RatFunc K) := by
  letI := rationalChartFunctionFieldAlgebra Q hQ
  apply IsScalarTower.of_algebraMap_eq
  intro p
  exact (rationalChartToFunctionField_polynomial Q hQ p).symm

theorem rationalChart_fractionRing (Q : K[X]) (hQ : Q ≠ 0) :
    letI := rationalChartFunctionFieldAlgebra Q hQ
    IsFractionRing (rationalChartRing Q) (RatFunc K) := by
  letI := rationalChartFunctionFieldAlgebra Q hQ
  letI := rationalChart_functionField_tower Q hQ
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers Q) (rationalChartRing Q) (RatFunc K)

theorem rationalChart_dedekind (Q : K[X]) (hQ : Q ≠ 0) :
    IsDedekindDomain (rationalChartRing Q) := by
  letI : IsDomain (rationalChartRing Q) := IsLocalization.Away.isDomain (rationalChartRing Q) hQ
  exact IsLocalization.isDedekindDomain K[X]
    (powers_le_nonZeroDivisors_of_noZeroDivisors hQ) (rationalChartRing Q)

end Ladic
