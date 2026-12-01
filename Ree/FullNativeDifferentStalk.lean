/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullMarkedNativeDifferentStalk
public import Ree.FullOffMarkedNativeDifferentStalk
public import Ladic.NativeDifferentGenericStalk

/-! Every original full normalization prime has trace-dual ideal equal
to the original scheme differential annihilator, and native quotient
length equal to original differential module length. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private theorem chartNativeIdeal_eq_top {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] {X : Scheme} (i : Spec (.of B) ⟶ X) [IsOpenImmersion i]
    (P : PrimeSpectrum B)
    (ht : (differentIdeal A B).map (algebraMap B (Localization.AtPrime P.asIdeal)) = ⊤) :
    Ladic.nativeSchemeChartStalkIdeal A B i P = ⊤ := by
  unfold Ladic.nativeSchemeChartStalkIdeal
  simpa only [Ideal.comap_top] using
    congrArg (fun I : Ideal (Localization.AtPrime P.asIdeal) =>
      I.comap (Ladic.openAffineStalkEquiv i P)) ht

private theorem stalkAnnihilator_eq_top_of_zero {X Y : Scheme} (f : X ⟶ Y) (x : X)
    (hz : Ladic.schemeStalkDifferentialLength f x = 0) :
    Ladic.schemeStalkKaehlerAnnihilator f x = ⊤ := by
  unfold Ladic.schemeStalkKaehlerAnnihilator
  unfold Ladic.schemeStalkDifferentialLength at hz
  exact Module.annihilator_eq_top_iff.mpr (Module.length_eq_zero_iff.mp hz)

private theorem ordinaryGenericNativeStalkComparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    (hb : reeQuotientCurve n (reeQuotientNormalizationChart n P) = genericPoint (gluedBaseScheme n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientPolynomialRing n) (reeQuotientNormalization n) (reeQuotientNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientNormalizationChart n P) ∧
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) P.asIdeal =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientNormalizationChart n P) := by
  letI : P.asIdeal.IsPrime := P.isPrime
  letI : Algebra (reeQuotientNormalization n) (Localization.AtPrime P.asIdeal) := OreLocalization.instAlgebra
  have hs := reeQuotientCurve_eq_generic_of_map_eq_generic n (reeQuotientNormalizationChart n P) hb
  have hP := Ladic.openChart_prime_eq_bot_of_generic (reeQuotientNormalizationChart n) P hs
  have ht : (differentIdeal (reeQuotientPolynomialRing n) (reeQuotientNormalization n)).map
      (algebraMap (reeQuotientNormalization n) (Localization.AtPrime P.asIdeal)) = ⊤ :=
    Ladic.nativeDifferent_localized_at_bot_top (A := reeQuotientPolynomialRing n) (B := reeQuotientNormalization n) P hP
  have hz : Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientNormalizationChart n P) = 0 :=
    (congrArg (Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)) hs).trans
      (reeFullQuotient_generic_differential_length_zero n)
  have ha : Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientNormalizationChart n P) = ⊤ :=
    stalkAnnihilator_eq_top_of_zero (reeQuotientCurve n) (reeQuotientNormalizationChart n P) hz
  constructor
  · exact (chartNativeIdeal_eq_top (A := reeQuotientPolynomialRing n) (B := reeQuotientNormalization n) (reeQuotientNormalizationChart n) P ht).trans ha.symm
  · exact (Ladic.localizedDifferentLength_eq_zero_of_mapped_top (reeQuotientPolynomialRing n) (reeQuotientNormalization n) P.asIdeal ht).trans hz.symm

theorem reeOrdinaryFull_native_stalk_comparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientPolynomialRing n) (reeQuotientNormalization n) (reeQuotientNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientNormalizationChart n P) ∧
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) P.asIdeal =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientNormalizationChart n P) := by
  by_cases hb : reeQuotientCurve n (reeQuotientNormalizationChart n P) = genericPoint (gluedBaseScheme n)
  · exact ordinaryGenericNativeStalkComparison n P hb
  · by_cases hm : reeQuotientCurve n (reeQuotientNormalizationChart n P) = reeQuotientCurve n (markedPoint n)
    · exact ⟨reeOrdinaryFullMarked_native_stalk_ideal n P hm,
        (reeOrdinaryFullMarked_native_different_length n P hm).trans
          (reeFullMarkedFiber_differential_length n _ hm).symm⟩
    · exact reeOrdinaryFull_offMarked_native_stalk_comparison n P hb hm

private theorem inverseGenericNativeStalkComparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hb : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) = genericPoint (gluedBaseScheme n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) (reeQuotientInverseNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) ∧
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) P.asIdeal =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) := by
  letI : P.asIdeal.IsPrime := P.isPrime
  letI : Algebra (reeQuotientInverseNormalization n) (Localization.AtPrime P.asIdeal) := OreLocalization.instAlgebra
  have hs := reeQuotientCurve_eq_generic_of_map_eq_generic n (reeQuotientInverseNormalizationChart n P) hb
  have hP := Ladic.openChart_prime_eq_bot_of_generic (reeQuotientInverseNormalizationChart n) P hs
  have ht : (differentIdeal (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)).map
      (algebraMap (reeQuotientInverseNormalization n) (Localization.AtPrime P.asIdeal)) = ⊤ :=
    Ladic.nativeDifferent_localized_at_bot_top (A := reeQuotientInversePolynomialRing n) (B := reeQuotientInverseNormalization n) P hP
  have hz : Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) = 0 :=
    (congrArg (Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)) hs).trans
      (reeFullQuotient_generic_differential_length_zero n)
  have ha : Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) = ⊤ :=
    stalkAnnihilator_eq_top_of_zero (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) hz
  constructor
  · exact (chartNativeIdeal_eq_top (A := reeQuotientInversePolynomialRing n) (B := reeQuotientInverseNormalization n) (reeQuotientInverseNormalizationChart n) P ht).trans ha.symm
  · exact (Ladic.localizedDifferentLength_eq_zero_of_mapped_top (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) P.asIdeal ht).trans hz.symm

theorem reeInverseFull_native_stalk_comparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) (reeQuotientInverseNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) ∧
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) P.asIdeal =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) := by
  by_cases hb : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) = genericPoint (gluedBaseScheme n)
  · exact inverseGenericNativeStalkComparison n P hb
  · by_cases hm : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) = reeQuotientCurve n (markedPoint n)
    · exact ⟨reeInverseFullMarked_native_stalk_ideal n P hm,
        (reeInverseFullMarked_native_different_length n P hm).trans
          (reeFullMarkedFiber_differential_length n _ hm).symm⟩
    · exact reeInverseFull_offMarked_native_stalk_comparison n P hb hm

theorem reeFullQuotient_annihilator_quotient_length_eq_differential (n : ℕ)
    (x : gluedScheme n) :
    Ladic.schemeStalkKaehlerAnnihilatorLength (reeQuotientCurve n) x =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x := by
  rcases reeQuotientNormalizationCharts_covered n x with ⟨P, rfl⟩ | ⟨P, rfl⟩
  · exact (Ladic.schemeChartStalkIdealLength_eq_native (reeQuotientPolynomialRing n)
      (reeQuotientNormalization n) (reeQuotientCurve n) (reeQuotientNormalizationChart n) P (reeOrdinaryFull_native_stalk_comparison n P).1).trans
        (reeOrdinaryFull_native_stalk_comparison n P).2
  · exact (Ladic.schemeChartStalkIdealLength_eq_native (reeQuotientInversePolynomialRing n)
      (reeQuotientInverseNormalization n) (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n) P (reeInverseFull_native_stalk_comparison n P).1).trans
        (reeInverseFull_native_stalk_comparison n P).2

end Ree.RationalEquationField
