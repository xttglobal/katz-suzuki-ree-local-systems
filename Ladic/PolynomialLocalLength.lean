/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! In the local ring of the affine line at c, the quotient by a nonzero
polynomial has module length equal to its root multiplicity at c. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

def polynomialPointIdeal (c : K) : Ideal K[X] := Ideal.span {X - C c}

instance polynomialPointIdeal_prime (c : K) : (polynomialPointIdeal c).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (prime_X_sub_C c)

theorem polynomialPointIdeal_ne_bot (c : K) : polynomialPointIdeal c ≠ ⊥ := by
  rw [polynomialPointIdeal, ne_eq, Ideal.span_singleton_eq_bot]
  exact X_sub_C_ne_zero c

variable (S : Type*) [CommRing S] [IsDomain S] [Algebra K[X] S]
variable (c : K) [IsLocalization.AtPrime S (polynomialPointIdeal c)] [IsLocalRing S]

theorem polynomialLocal_span_eq_pow (P : K[X]) (hP : P ≠ 0) :
    Ideal.span {algebraMap K[X] S P} =
      IsLocalRing.maximalIdeal S ^ P.rootMultiplicity c := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP c
  have hQ' : Q ∈ (polynomialPointIdeal c).primeCompl := by
    change Q ∉ Ideal.span {X - C c}
    simpa only [Ideal.mem_span_singleton] using hQ
  have hu : IsUnit (algebraMap K[X] S Q) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S (polynomialPointIdeal c) Q).mpr hQ'
  have hm : Ideal.span {algebraMap K[X] S (X - C c)} = IsLocalRing.maximalIdeal S := by
    calc
      _ = (polynomialPointIdeal c).map (algebraMap K[X] S) := by
        rw [polynomialPointIdeal, Ideal.map_span, Set.image_singleton]
      _ = _ := IsLocalization.AtPrime.map_eq_maximalIdeal (polynomialPointIdeal c) S
  conv_lhs => rw [hPQ]
  rw [map_mul, map_pow, Ideal.span_singleton_mul_right_unit hu,
    ← Ideal.span_singleton_pow, hm]

theorem polynomialLocal_quotient_length (P : K[X]) (hP : P ≠ 0) :
    Module.length S (S ⧸ Ideal.span {algebraMap K[X] S P}) =
      (P.rootMultiplicity c : ℕ∞) := by
  letI : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain K[X]
      (polynomialPointIdeal_ne_bot c) S
  rw [polynomialLocal_span_eq_pow S c P hP,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

end Ladic
