/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalLocalFinite

@[expose] public noncomputable section

/-! The rational base valuation ring is the localization of k[t] at (t),
with its original embedding into k(t) retained. -/

namespace Ree.RationalEquationField

open IsDedekindDomain.HeightOneSpectrum

abbrev PolynomialBase (n : ℕ) := Polynomial (LaurentTower.Constants n)

def basePrime (n : ℕ) := Polynomial.idealX (LaurentTower.Constants n)

theorem baseValuation_eq_adic (n : ℕ) :
    baseValuation n = (basePrime n).valuation (Base n) := by
  ext x
  exact (RatFunc.valuation_eq_LaurentSeries_valuation (LaurentTower.Constants n) x).symm

theorem baseLocalization_eq (n : ℕ) :
    valuationSubringAtPrime (Base n) (basePrime n) = baseValuationRing n := by
  rw [valuationSubringAtPrime_eq_valuationSubring, baseValuationRing, baseValuation_eq_adic]

def baseLocalizationEquiv (n : ℕ) :
    valuationSubringAtPrime (Base n) (basePrime n) ≃+* baseValuationRing n :=
  RingEquiv.subringCongr (congrArg ValuationSubring.toSubring (baseLocalization_eq n))

instance polynomialBaseAlgebra (n : ℕ) : Algebra (PolynomialBase n) (baseValuationRing n) :=
  ((baseLocalizationEquiv n).toRingHom.comp
    (algebraMap (PolynomialBase n) (valuationSubringAtPrime (Base n) (basePrime n)))).toAlgebra

instance polynomialBaseTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (baseValuationRing n) (Base n) :=
  IsScalarTower.of_algebraMap_eq' rfl

def baseLocalizationAlgEquiv (n : ℕ) :
    valuationSubringAtPrime (Base n) (basePrime n) ≃ₐ[PolynomialBase n] baseValuationRing n :=
  { baseLocalizationEquiv n with commutes' := fun _ => rfl }

instance baseValuationRing_localization (n : ℕ) :
    IsLocalization (basePrime n).asIdeal.primeCompl (baseValuationRing n) :=
  IsLocalization.isLocalization_of_algEquiv _ (baseLocalizationAlgEquiv n)

end Ree.RationalEquationField
