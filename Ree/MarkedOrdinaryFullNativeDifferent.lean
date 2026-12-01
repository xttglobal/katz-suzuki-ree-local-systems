/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedOrdinaryMiddlePrimeIndex
public import Ree.MarkedNormalizationUpperDifferentLength
public import Ree.NormalizationDifferentLengthTower
public import Ladic.LocalizedDifferentLengthZero

/-! The full-group different at the original ordinary marked prime has
the Borel exponent: the contracted middle prime is unramified, so the
middle term of the different tower is zero. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedOrdFullDifferent_globalModule (n : ℕ) :
    Module (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  reeNormalizationTower_module n
local instance markedOrdFullDifferent_globalSMul (n : ℕ) :
    SMul (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  reeNormalizationTower_smul n
local instance markedOrdFullDifferent_middlePrimeAlgebra (n : ℕ)
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] :
    Algebra (reeIntermediateNormalization n) (Localization.AtPrime Q) := OreLocalization.instAlgebra
local instance markedOrdFullDifferent_middlePrimeSMul (n : ℕ)
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] :
    SMul (reeIntermediateNormalization n) (Localization.AtPrime Q) := Algebra.toSMul

private theorem nativeLength_eq_upper_of_middle_zero {a b e d : ℕ∞}
    (h : a = b + e*d) (hd : d = 0) : a = b := by
  rw [hd, mul_zero, add_zero] at h
  exact h

variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)

local instance markedOrdFullDifferent_kernelPrime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance markedOrdFullDifferent_fullPrimeAlgebra :
    Algebra (reeQuotientNormalization n) (Localization.AtPrime (RingHom.ker φ)) :=
  OreLocalization.instAlgebra
local instance markedOrdFullDifferent_fullPrimeSMul :
    SMul (reeQuotientNormalization n) (Localization.AtPrime (RingHom.ker φ)) := Algebra.toSMul

include ha

theorem reeMarkedOrdinaryFullPrime_ne_bot : RingHom.ker φ ≠ ⊥ := by
  let p := (reeMarkedOrdinaryBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedOrdinaryBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientPolynomialRing n) (RingHom.ker φ)
  exact Ideal.ne_bot_of_liesOver_of_ne_bot (reeQuotientPolynomial_closed_ne_bot n p) (RingHom.ker φ)

theorem reeMarkedOrdinaryMiddlePrime_unramified :
    Algebra.IsUnramifiedAt (reeQuotientPolynomialRing n)
      ((RingHom.ker φ).under (reeIntermediateNormalization n)) := by
  let p := (reeMarkedOrdinaryBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedOrdinaryBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientPolynomialRing n) (RingHom.ker φ)
  exact (reeIntermediateNormalization_unramified_iff n p _).mpr
    (reeMarkedOrdinaryMiddlePrime_index_one n φ ha)

theorem reeMarkedOrdinaryMiddleDifferent_native_length_zero :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)
      ((RingHom.ker φ).under (reeIntermediateNormalization n)) = 0 := by
  let p := (reeMarkedOrdinaryBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedOrdinaryBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientPolynomialRing n) (RingHom.ker φ)
  have ht := (reeIntermediateNormalization_localized_different_top n p
    ((RingHom.ker φ).under (reeIntermediateNormalization n))).mpr
      (reeMarkedOrdinaryMiddlePrime_index_one n φ ha)
  exact Ladic.localizedDifferentLength_eq_zero_of_mapped_top
    (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)
    ((RingHom.ker φ).under (reeIntermediateNormalization n)) ht

theorem reeMarkedOrdinaryFullDifferent_native_length :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n)
      (RingHom.ker φ) = (markedDifferentExponent n : ℕ∞) := by
  have h := reeNormalizationTower_different_length n (RingHom.ker φ)
    (reeMarkedOrdinaryFullPrime_ne_bot n φ ha)
  have he := nativeLength_eq_upper_of_middle_zero h
    (reeMarkedOrdinaryMiddleDifferent_native_length_zero n φ ha)
  exact he.trans (markedOrdinaryUpperDifferent_native_length n φ ha)

theorem reeMarkedOrdinaryFullDifferent_native_length_eq_originalBorelStalk :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n)
      (RingHom.ker φ) = Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (markedPoint n) :=
  (reeMarkedOrdinaryFullDifferent_native_length n φ ha).trans
    (markedGluedCover_differential_length n).symm

theorem reeMarkedOrdinaryFullDifferent_native_pow :
    (differentIdeal (reeQuotientPolynomialRing n) (reeQuotientNormalization n)).map
      (algebraMap (reeQuotientNormalization n) (Localization.AtPrime (RingHom.ker φ))) =
        IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker φ)) ^
          markedDifferentExponent n := by
  letI := markedOrdinaryUpperPrime_discrete n φ ha
  exact Ladic.dvr_ideal_eq_pow_of_quotient_length _ _
    (reeMarkedOrdinaryFullDifferent_native_length n φ ha)

end Ree.RationalEquationField
