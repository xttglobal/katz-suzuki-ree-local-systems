/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedInverseMiddlePrimeIndex
public import Ree.MarkedNormalizationInverseUpperDifferentLength
public import Ree.NormalizationDifferentLengthTower
public import Ladic.LocalizedDifferentLengthZero

/-! The full-group different at the original inverse marked prime has
the Borel exponent: the contracted middle prime is unramified, so the
middle term of the different tower is zero. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance markedInvFullDifferent_globalModule (n : ℕ) :
    Module (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  reeInverseNormalizationTower_module n
local instance markedInvFullDifferent_globalSMul (n : ℕ) :
    SMul (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  reeInverseNormalizationTower_smul n
local instance markedInvFullDifferent_middlePrimeAlgebra (n : ℕ)
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] :
    Algebra (reeIntermediateInverseNormalization n) (Localization.AtPrime Q) := OreLocalization.instAlgebra
local instance markedInvFullDifferent_middlePrimeSMul (n : ℕ)
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] :
    SMul (reeIntermediateInverseNormalization n) (Localization.AtPrime Q) := Algebra.toSMul

private theorem nativeLength_eq_upper_of_middle_zero {a b e d : ℕ∞}
    (h : a = b + e*d) (hd : d = 0) : a = b := by
  rw [hd, mul_zero, add_zero] at h
  exact h

variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)

local instance markedInvFullDifferent_kernelPrime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance markedInvFullDifferent_fullPrimeAlgebra :
    Algebra (reeQuotientInverseNormalization n) (Localization.AtPrime (RingHom.ker φ)) :=
  OreLocalization.instAlgebra
local instance markedInvFullDifferent_fullPrimeSMul :
    SMul (reeQuotientInverseNormalization n) (Localization.AtPrime (RingHom.ker φ)) := Algebra.toSMul

include ha

theorem reeMarkedInverseFullPrime_ne_bot : RingHom.ker φ ≠ ⊥ := by
  let p := (reeMarkedInverseBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedInverseBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientInversePolynomialRing n) (RingHom.ker φ)
  exact Ideal.ne_bot_of_liesOver_of_ne_bot (reeQuotientInversePolynomial_closed_ne_bot n p) (RingHom.ker φ)

theorem reeMarkedInverseMiddlePrime_unramified :
    Algebra.IsUnramifiedAt (reeQuotientInversePolynomialRing n)
      ((RingHom.ker φ).under (reeIntermediateInverseNormalization n)) := by
  let p := (reeMarkedInverseBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedInverseBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientInversePolynomialRing n) (RingHom.ker φ)
  exact (reeIntermediateInverseNormalization_unramified_iff n p _).mpr
    (reeMarkedInverseMiddlePrime_index_one n φ ha)

theorem reeMarkedInverseMiddleDifferent_native_length_zero :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n)
      ((RingHom.ker φ).under (reeIntermediateInverseNormalization n)) = 0 := by
  let p := (reeMarkedInverseBasePrime n φ).asIdeal
  letI : p.IsMaximal := reeMarkedInverseBasePrime_maximal n φ ha
  letI : (RingHom.ker φ).LiesOver p :=
    Ideal.over_under (A := reeQuotientInversePolynomialRing n) (RingHom.ker φ)
  have ht := (reeIntermediateInverseNormalization_localized_different_top n p
    ((RingHom.ker φ).under (reeIntermediateInverseNormalization n))).mpr
      (reeMarkedInverseMiddlePrime_index_one n φ ha)
  exact Ladic.localizedDifferentLength_eq_zero_of_mapped_top
    (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n)
    ((RingHom.ker φ).under (reeIntermediateInverseNormalization n)) ht

theorem reeMarkedInverseFullDifferent_native_length :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)
      (RingHom.ker φ) = (markedDifferentExponent n : ℕ∞) := by
  have h := reeInverseNormalizationTower_different_length n (RingHom.ker φ)
    (reeMarkedInverseFullPrime_ne_bot n φ ha)
  have he := nativeLength_eq_upper_of_middle_zero h
    (reeMarkedInverseMiddleDifferent_native_length_zero n φ ha)
  exact he.trans (markedInverseUpperDifferent_native_length n φ ha)

theorem reeMarkedInverseFullDifferent_native_length_eq_originalBorelStalk :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)
      (RingHom.ker φ) = Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (markedPoint n) :=
  (reeMarkedInverseFullDifferent_native_length n φ ha).trans
    (markedGluedCover_differential_length n).symm

theorem reeMarkedInverseFullDifferent_native_pow :
    (differentIdeal (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)).map
      (algebraMap (reeQuotientInverseNormalization n) (Localization.AtPrime (RingHom.ker φ))) =
        IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker φ)) ^
          markedDifferentExponent n := by
  letI := markedInverseUpperPrime_discrete n φ ha
  exact Ladic.dvr_ideal_eq_pow_of_quotient_length _ _
    (reeMarkedInverseFullDifferent_native_length n φ ha)

end Ree.RationalEquationField
