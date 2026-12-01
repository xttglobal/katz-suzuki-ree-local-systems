/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityPoint
import Suzuki.QuadraticInfinityGeneric
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! The local ring at the unique point above infinity is a DVR. Its
uniformizer is `w`, and `z` is associated to `w²`.
-/

namespace Suzuki

open Polynomial IsLocalRing

variable {K : Type*} [Field K]

attribute [local instance] quadraticInfinityAlgebra_isDomain

abbrev QuadraticInfinityLocalRing (K : Type*) [Field K] (n : ℕ) :=
  Localization.AtPrime (quadraticInfinityIdeal (K := K) n)

instance quadraticInfinityLocalRing_isDomain (n : ℕ) : IsDomain (QuadraticInfinityLocalRing K n) :=
  IsLocalization.isDomain_of_atPrime _ (quadraticInfinityIdeal (K := K) n)

noncomputable def quadraticInfinityLocalZ (n : ℕ) : QuadraticInfinityLocalRing K n :=
  algebraMap (QuadraticInfinityAlgebra K n) _ (quadraticInfinityZ n)

noncomputable def quadraticInfinityLocalW (n : ℕ) : QuadraticInfinityLocalRing K n :=
  algebraMap (QuadraticInfinityAlgebra K n) _ (quadraticInfinityW n)

noncomputable def quadraticInfinityFactor (n : ℕ) : QuadraticInfinityAlgebra K n :=
  1 + (1 - quadraticInfinityW n) * quadraticInfinityZ n ^ h n

theorem quadraticInfinity_factorization (n : ℕ) :
    quadraticInfinityW (K := K) n ^ 2 = quadraticInfinityZ n * quadraticInfinityFactor n := by
  have hh := quadraticInfinity_equation (K := K) n
  rw [quadraticInfinityFactor, pow_succ] at *
  linear_combination hh

theorem quadraticInfinityFactor_origin (n : ℕ) :
    quadraticInfinityOrigin (K := K) n (quadraticInfinityFactor n) = 1 := by
  simp only [quadraticInfinityFactor, map_add, map_one, map_mul, map_sub, map_pow,
    quadraticInfinityOrigin_Z, quadraticInfinityOrigin_W]
  have hh : h n ≠ 0 := by simp [h]
  simp [hh]

theorem quadraticInfinityFactor_local_isUnit (n : ℕ) :
    IsUnit (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n)
      (quadraticInfinityFactor n)) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff _ (quadraticInfinityIdeal n) _).mpr
  change quadraticInfinityOrigin n (quadraticInfinityFactor n) ≠ 0
  rw [quadraticInfinityFactor_origin]
  exact one_ne_zero

theorem quadraticInfinityLocal_factorization (n : ℕ) :
    quadraticInfinityLocalW (K := K) n ^ 2 = quadraticInfinityLocalZ n *
      algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n)
        (quadraticInfinityFactor n) := by
  simpa only [map_pow, map_mul, quadraticInfinityLocalW, quadraticInfinityLocalZ] using
    congrArg (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n))
      (quadraticInfinity_factorization n)

theorem quadraticInfinityLocalW_dvd_Z (n : ℕ) :
    quadraticInfinityLocalW (K := K) n ∣ quadraticInfinityLocalZ n := by
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp (quadraticInfinityFactor_local_isUnit (K := K) n)
  refine ⟨quadraticInfinityLocalW n * c, ?_⟩
  calc
    quadraticInfinityLocalZ n = quadraticInfinityLocalZ n *
        (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n)
          (quadraticInfinityFactor n) * c) := by rw [hc, mul_one]
    _ = quadraticInfinityLocalW n ^ 2 * c := by
      rw [← mul_assoc, ← quadraticInfinityLocal_factorization]
    _ = _ := by ring

theorem quadraticInfinityLocal_maximalIdeal (n : ℕ) :
    maximalIdeal (QuadraticInfinityLocalRing K n) = Ideal.span {quadraticInfinityLocalW n} := by
  have hh : maximalIdeal (QuadraticInfinityLocalRing K n) =
      Ideal.span {quadraticInfinityLocalZ n, quadraticInfinityLocalW n} := by
    calc
      _ = Ideal.map (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n))
          (quadraticInfinityIdeal n) :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal (quadraticInfinityIdeal (K := K) n) _).symm
      _ = Ideal.map (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n))
          (Ideal.span {quadraticInfinityZ n, quadraticInfinityW n}) :=
        congrArg (Ideal.map (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n)))
          (quadraticInfinityIdeal_eq_span n)
      _ = _ := by rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]; rfl
  rw [hh]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.mem_span_singleton.mpr (quadraticInfinityLocalW_dvd_Z n)
    · have hx' : x = quadraticInfinityLocalW n := Set.mem_singleton_iff.mp hx
      subst x
      exact Ideal.subset_span (by simp)
  · apply Ideal.span_mono
    intro x hx
    have hx' : x = quadraticInfinityLocalW n := Set.mem_singleton_iff.mp hx
    subst x
    simp

theorem quadraticInfinityLocalW_ne_zero (n : ℕ) : quadraticInfinityLocalW (K := K) n ≠ 0 := by
  apply (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective
    (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n))).mpr
  exact quadraticAdjoinRoot_root_ne_zero _ (quadraticInfinityPolynomial_monic n)
    (quadraticInfinityPolynomial_natDegree n)

instance quadraticInfinityLocalRing_discrete (n : ℕ) :
    IsDiscreteValuationRing (QuadraticInfinityLocalRing K n) := by
  have hp : (maximalIdeal (QuadraticInfinityLocalRing K n)).IsPrincipal :=
    ⟨⟨quadraticInfinityLocalW n, quadraticInfinityLocal_maximalIdeal n⟩⟩
  letI : IsPrincipalIdealRing (QuadraticInfinityLocalRing K n) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (QuadraticInfinityLocalRing K n)).out 4 0).mp hp
  refine { not_a_field' := ?_ }
  rw [quadraticInfinityLocal_maximalIdeal, ne_eq, Ideal.span_singleton_eq_bot]
  exact quadraticInfinityLocalW_ne_zero n

theorem quadraticInfinityLocalW_irreducible (n : ℕ) :
    Irreducible (quadraticInfinityLocalW (K := K) n) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (quadraticInfinityLocal_maximalIdeal n)

theorem quadraticInfinityLocalZ_associated_W_sq (n : ℕ) :
    Associated (quadraticInfinityLocalZ (K := K) n) (quadraticInfinityLocalW n ^ 2) := by
  obtain ⟨u, hu⟩ := quadraticInfinityFactor_local_isUnit (K := K) n
  exact ⟨u, by rw [hu, ← quadraticInfinityLocal_factorization]⟩

theorem quadraticInfinityLocalW_addVal (n : ℕ) :
    IsDiscreteValuationRing.addVal (QuadraticInfinityLocalRing K n) (quadraticInfinityLocalW n) = 1 :=
  IsDiscreteValuationRing.addVal_uniformizer (quadraticInfinityLocalW_irreducible n)

theorem quadraticInfinityLocalZ_addVal (n : ℕ) :
    IsDiscreteValuationRing.addVal (QuadraticInfinityLocalRing K n) (quadraticInfinityLocalZ n) = 2 := by
  rw [(IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr
    (quadraticInfinityLocalZ_associated_W_sq n)]
  exact (quadraticInfinityLocalW_irreducible n).addVal_pow 2

noncomputable def quadraticInfinityLocalResidueEquiv (n : ℕ) :
    ResidueField (QuadraticInfinityLocalRing K n) ≃+* K :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal (quadraticInfinityIdeal n)
    (QuadraticInfinityLocalRing K n)).symm.trans (quadraticInfinityResidueEquiv n).toRingEquiv

theorem quadraticInfinityLocalResidueEquiv_mk (n : ℕ) (x : QuadraticInfinityAlgebra K n) :
    quadraticInfinityLocalResidueEquiv n (Ideal.Quotient.mk _
      (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n) x)) =
      quadraticInfinityOrigin n x := by
  change quadraticInfinityResidueEquiv n
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal (quadraticInfinityIdeal n)
      (QuadraticInfinityLocalRing K n)).symm (Ideal.Quotient.mk _ (algebraMap _ _ x))) = _
  rw [← IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk
    (quadraticInfinityIdeal (K := K) n) (QuadraticInfinityLocalRing K n), RingEquiv.symm_apply_apply,
    quadraticInfinityResidueEquiv_mk]

end Suzuki
