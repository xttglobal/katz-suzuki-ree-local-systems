/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartLocalTarget
public import Ladic.RationalChartFunctionField
public import Ladic.SchemeStalkDifferentialLength
public import Mathlib.AlgebraicGeometry.FunctionField

/-! A nonvanishing rational Jacobian becomes a unit at the generic point.
The differential module and the scheme stalk module vanish. -/
@[expose] public noncomputable section
namespace Ladic
open Polynomial CategoryTheory AlgebraicGeometry
variable {K : Type*} [Field K]

theorem rationalChartLocalKaehler_length_zero_of_notMem (P Q : K[X])
    (p : PrimeSpectrum (rationalChartRing Q))
    (hp : rationalChartPolynomialMap Q (wronskian Q P) ∉ p.asIdeal) :
    Module.length (rationalChartLocalRing Q p) (rationalChartLocalDifferentials P Q p) = 0 := by
  have hu : IsUnit (rationalChartLocalPolynomialMap Q p (wronskian Q P)) :=
    IsLocalization.map_units (M := p.asIdeal.primeCompl) (rationalChartLocalRing Q p)
      ⟨rationalChartPolynomialMap Q (wronskian Q P), hp⟩
  rw [(rationalChartLocalKaehlerEquiv P Q p).length_eq,
    Ideal.span_singleton_eq_top.mpr hu]
  exact Module.length_eq_zero

theorem rationalSchemeStalkDifferentialLength_zero_of_notMem (P Q : K[X])
    (p : PrimeSpectrum (rationalChartRing Q))
    (hp : rationalChartPolynomialMap Q (wronskian Q P) ∉ p.asIdeal) :
    schemeStalkDifferentialLength
      (Spec.map (CommRingCat.ofHom (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom)) p = 0 := by
  rw [schemeStalkDifferentialLength_Spec]
  exact (rationalChartLocalTargetKaehlerEquiv P Q p).length_eq.symm.trans
    (rationalChartLocalKaehler_length_zero_of_notMem P Q p hp)

theorem rationalSchemeGenericDifferentialLength_zero (P Q : K[X]) (hQ : Q ≠ 0)
    (hw : wronskian Q P ≠ 0) :
    letI := Localization.Away.isDomain hQ
    schemeStalkDifferentialLength
      (Spec.map (CommRingCat.ofHom (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom))
      (⊥ : PrimeSpectrum (rationalChartRing Q)) = 0 := by
  letI := Localization.Away.isDomain hQ
  apply rationalSchemeStalkDifferentialLength_zero_of_notMem
  change rationalChartPolynomialMap Q (wronskian Q P) ∉ (⊥ : Ideal (rationalChartRing Q))
  rw [Ideal.mem_bot]
  intro hz
  have he : algebraMap K[X] (RatFunc K) (wronskian Q P) = 0 :=
    (rationalChartToFunctionField_polynomial Q hQ (wronskian Q P)).symm.trans
      ((congrArg (rationalChartToFunctionField Q hQ) hz).trans (map_zero _))
  exact hw (RatFunc.algebraMap_injective K
    (he.trans (map_zero (algebraMap K[X] (RatFunc K))).symm))

end Ladic
