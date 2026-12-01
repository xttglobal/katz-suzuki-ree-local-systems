/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartLocalLength
public import Ladic.KaehlerUnramifiedBase
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.RingTheory.Length

/-! The map between source and target local rings of a rational chart.
Its differential module has the already computed length; no finiteness
assertion about a localization at one source prime is used. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

def rationalChartLocalRingHom (P Q : K[X]) (p : PrimeSpectrum (rationalChartRing Q)) :
    Localization.AtPrime (p.asIdeal.comap (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom) →+*
      rationalChartLocalRing Q p :=
  Localization.localRingHom _ p.asIdeal (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom rfl

def rationalChartStalkDifferentials (P Q : K[X]) (p : PrimeSpectrum (rationalChartRing Q)) :=
  CommRingCat.KaehlerDifferential (CommRingCat.ofHom (rationalChartLocalRingHom P Q p))

def rationalChartLocalTargetKaehlerEquiv (P Q : K[X]) (p : PrimeSpectrum (rationalChartRing Q)) :
    rationalChartLocalDifferentials P Q p ≃ₗ[rationalChartLocalRing Q p]
      rationalChartStalkDifferentials P Q p := by
  let q := p.asIdeal.comap (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom
  letI := rationalChartLocalTargetAlgebra P Q p
  letI := (rationalChartLocalRingHom P Q p).toAlgebra
  letI : Module K[X] (rationalChartLocalRing Q p) := Algebra.toModule
  letI : SMul K[X] (rationalChartLocalRing Q p) := Algebra.toSMul
  letI : IsScalarTower K[X] (Localization.AtPrime q) (rationalChartLocalRing Q p) :=
    IsScalarTower.of_algebraMap_eq (fun x =>
      (Localization.localRingHom_to_map q p.asIdeal
        (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom rfl x).symm)
  letI : Algebra.FormallyEtale K[X] (Localization.AtPrime q) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.AtPrime q) q.primeCompl
  exact kaehlerUnramifiedBaseEquiv K[X] (Localization.AtPrime q) (rationalChartLocalRing Q p)

theorem rationalChartStalkKaehler_length (P Q : K[X]) (hQ : Q ≠ 0)
    (p : PrimeSpectrum (rationalChartRing Q)) (c : K)
    (hp : p.asIdeal.comap (rationalChartPolynomialMap Q).toRingHom = polynomialPointIdeal c)
    (hw : wronskian Q P ≠ 0) :
    Module.length (rationalChartLocalRing Q p) (rationalChartStalkDifferentials P Q p) =
      ((wronskian Q P).rootMultiplicity c : ℕ∞) := by
  rw [← (rationalChartLocalTargetKaehlerEquiv P Q p).length_eq]
  exact rationalChartLocalKaehler_length P Q hQ p c hp hw

end Ladic
