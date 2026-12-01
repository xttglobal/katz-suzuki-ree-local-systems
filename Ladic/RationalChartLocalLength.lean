/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartKaehler
public import Ladic.LocalizedCyclicKaehler
public import Ladic.PolynomialLocalLength
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Local differential lengths on a rational chart. Source and target
scalar maps are specified separately, so the relative module uses the
rational map P/Q while the local parameter is the source coordinate. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

abbrev rationalChartLocalRing (Q : K[X]) (p : PrimeSpectrum (rationalChartRing Q)) :=
  Localization.AtPrime p.asIdeal

def rationalChartLocalPolynomialMap (Q : K[X]) (p : PrimeSpectrum (rationalChartRing Q)) :
    K[X] →+* rationalChartLocalRing Q p :=
  (algebraMap (rationalChartRing Q) (rationalChartLocalRing Q p)).comp
    (rationalChartPolynomialMap Q).toRingHom

abbrev rationalChartLocalTargetAlgebra (P Q : K[X]) (p : PrimeSpectrum (rationalChartRing Q)) :
    Algebra K[X] (rationalChartLocalRing Q p) :=
  ((algebraMap (rationalChartRing Q) (rationalChartLocalRing Q p)).comp
    (aeval (rationalChartCoordinate P Q)).toRingHom).toAlgebra

abbrev rationalChartLocalDifferentials (P Q : K[X]) (p : PrimeSpectrum (rationalChartRing Q)) :=
  letI := rationalChartLocalTargetAlgebra P Q p
  Ω[rationalChartLocalRing Q p⁄K[X]]

instance rationalChartLocalDifferentials_module (P Q : K[X])
    (p : PrimeSpectrum (rationalChartRing Q)) :
    Module (rationalChartLocalRing Q p) (rationalChartLocalDifferentials P Q p) :=
  letI := rationalChartLocalTargetAlgebra P Q p
  inferInstanceAs (Module (rationalChartLocalRing Q p) Ω[rationalChartLocalRing Q p⁄K[X]])

def rationalChartLocalKaehlerEquiv (P Q : K[X]) (p : PrimeSpectrum (rationalChartRing Q)) :
    rationalChartLocalDifferentials P Q p ≃ₗ[rationalChartLocalRing Q p]
      rationalChartLocalRing Q p ⧸ Ideal.span
        {rationalChartLocalPolynomialMap Q p (wronskian Q P)} := by
  letI := rationalChartTargetAlgebra P Q
  letI := rationalChartLocalTargetAlgebra P Q p
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  letI : Module K[X] (rationalChartLocalRing Q p) := Algebra.toModule
  letI : SMul K[X] (rationalChartRing Q) := Algebra.toSMul
  letI : SMul K[X] (rationalChartLocalRing Q p) := Algebra.toSMul
  letI : IsScalarTower K[X] (rationalChartRing Q) (rationalChartLocalRing Q p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.FormallyEtale (rationalChartRing Q) (rationalChartLocalRing Q p) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := rationalChartLocalRing Q p) p.asIdeal.primeCompl
  have e := localizedCyclicKaehlerEquiv K[X] (rationalChartRing Q) (rationalChartLocalRing Q p)
    (Ideal.span {rationalChartPolynomialMap Q (wronskian Q P)}) (rationalChartKaehlerEquiv P Q)
  rw [Ideal.map_span, Set.image_singleton] at e
  exact e

theorem rationalChartLocalKaehler_length (P Q : K[X]) (hQ : Q ≠ 0)
    (p : PrimeSpectrum (rationalChartRing Q)) (c : K)
    (hp : p.asIdeal.comap (rationalChartPolynomialMap Q).toRingHom = polynomialPointIdeal c)
    (hw : wronskian Q P ≠ 0) :
    Module.length (rationalChartLocalRing Q p) (rationalChartLocalDifferentials P Q p) =
      ((wronskian Q P).rootMultiplicity c : ℕ∞) := by
  letI := Localization.Away.isDomain hQ
  letI : IsLocalization.AtPrime (rationalChartLocalRing Q p) (polynomialPointIdeal c) := by
    have h : IsLocalization.AtPrime (rationalChartLocalRing Q p)
        (p.asIdeal.comap (rationalChartPolynomialMap Q).toRingHom) := by
      change IsLocalization.AtPrime (Localization.AtPrime p.asIdeal)
        (p.asIdeal.comap (algebraMap K[X] (Localization.Away Q)))
      infer_instance
    simpa only [hp] using h
  rw [(rationalChartLocalKaehlerEquiv P Q p).length_eq]
  exact polynomialLocal_quotient_length (rationalChartLocalRing Q p) c (wronskian Q P) hw

theorem rationalChartLocalKaehler_annihilator (P Q : K[X]) (hQ : Q ≠ 0)
    (p : PrimeSpectrum (rationalChartRing Q)) (c : K)
    (hp : p.asIdeal.comap (rationalChartPolynomialMap Q).toRingHom = polynomialPointIdeal c)
    (hw : wronskian Q P ≠ 0) :
    Module.annihilator (rationalChartLocalRing Q p) (rationalChartLocalDifferentials P Q p) =
      IsLocalRing.maximalIdeal (rationalChartLocalRing Q p) ^ (wronskian Q P).rootMultiplicity c := by
  letI := Localization.Away.isDomain hQ
  letI : IsLocalization.AtPrime (rationalChartLocalRing Q p) (polynomialPointIdeal c) := by
    have h : IsLocalization.AtPrime (rationalChartLocalRing Q p)
        (p.asIdeal.comap (rationalChartPolynomialMap Q).toRingHom) := by
      change IsLocalization.AtPrime (Localization.AtPrime p.asIdeal)
        (p.asIdeal.comap (algebraMap K[X] (Localization.Away Q)))
      infer_instance
    simpa only [hp] using h
  rw [(rationalChartLocalKaehlerEquiv P Q p).annihilator_eq, Ideal.annihilator_quotient]
  exact polynomialLocal_span_eq_pow (rationalChartLocalRing Q p) c (wronskian Q P) hw

end Ladic
