/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInfinityReducedEquation
import Suzuki.ASOddPolynomial
import Suzuki.QuadraticAdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The first ramified stage of the same original Airy infinity equation.
With t=X⁻¹ and U=t^k u, where 2k=e+1, the first AS equation is U²+t^k
U=t. Its origin has a DVR local ring, uniformizer U and residue K. The
generic map retains the rational first-AS coordinate u. -/
noncomputable section
namespace Suzuki
open Polynomial IsLocalRing
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAiryFirstInfinityWeight (n : ℕ) : ℕ := h n * (h n - 1) + 1

theorem originalAiryFirstInfinityWeight_twice (n : ℕ) :
    2 * originalAiryFirstInfinityWeight n = e n + 1 := by
  rw [originalAiryFirstInfinityWeight, e_eq]
  ring

def originalAiryFirstInfinityPolynomial (n : ℕ) : K[X][X] :=
  X ^ 2 + C (X ^ originalAiryFirstInfinityWeight n) * X - C X

theorem originalAiryFirstInfinityPolynomial_monic (n : ℕ) :
    (originalAiryFirstInfinityPolynomial (K := K) n).Monic := by
  rw [originalAiryFirstInfinityPolynomial, add_sub_assoc, sub_eq_add_neg, ← map_neg]
  exact monic_X_pow_add degree_linear_lt

theorem originalAiryFirstInfinityPolynomial_natDegree (n : ℕ) :
    (originalAiryFirstInfinityPolynomial (K := K) n).natDegree = 2 := by
  simpa only [originalAiryFirstInfinityPolynomial, C_1, one_mul, map_neg,
    ← sub_eq_add_neg] using
    (natDegree_quadratic (a := (1 : K[X]))
      (b := X ^ originalAiryFirstInfinityWeight n) (c := -(X : K[X])) one_ne_zero)

theorem originalAiryFirstInfinityPolynomial_irreducible (n : ℕ) :
    Irreducible (originalAiryFirstInfinityPolynomial (K := K) n) := by
  let P : Ideal K[X] := Ideal.span {(X : K[X])}
  have hP : P.IsPrime := Ideal.isPrime_span_singleton_of_prime prime_X
  have hc₀ : (originalAiryFirstInfinityPolynomial (K := K) n).coeff 0 = -(X : K[X]) := by
    simp [originalAiryFirstInfinityPolynomial]
  have hc₁ : (originalAiryFirstInfinityPolynomial (K := K) n).coeff 1 =
      (X : K[X]) ^ originalAiryFirstInfinityWeight n := by
    simp [originalAiryFirstInfinityPolynomial]
    rw [← map_pow, coeff_C_zero]
  have he : (originalAiryFirstInfinityPolynomial (K := K) n).IsEisensteinAt P := by
    refine (originalAiryFirstInfinityPolynomial_monic n).isEisensteinAt_of_mem_of_notMem
      hP.ne_top ?_ ?_
    · intro j hj
      rw [originalAiryFirstInfinityPolynomial_natDegree] at hj
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · rw [hc₀]
        exact P.neg_mem (Ideal.subset_span (Set.mem_singleton X))
      · rw [hc₁]
        apply Ideal.mem_span_singleton.mpr
        exact dvd_pow_self X (by simp [originalAiryFirstInfinityWeight])
    · rw [hc₀]
      rw [Ideal.neg_mem_iff]
      change (X : K[X]) ∉ (Ideal.span {(X : K[X])}) ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro hx
      have hz := (X_pow_dvd_iff.mp hx) 1 (by decide)
      exact one_ne_zero (by simpa only [coeff_X_one] using hz)
  exact he.irreducible hP (originalAiryFirstInfinityPolynomial_monic n).isPrimitive
    (by rw [originalAiryFirstInfinityPolynomial_natDegree]; decide)

abbrev OriginalAiryFirstInfinityAlgebra (K : Type) [Field K] (n : ℕ) :=
  AdjoinRoot (originalAiryFirstInfinityPolynomial (K := K) n)

instance originalAiryFirstInfinityAlgebra_domain (n : ℕ) :
    IsDomain (OriginalAiryFirstInfinityAlgebra K n) :=
  AdjoinRoot.isDomain_of_prime
    (irreducible_iff_prime.mp (originalAiryFirstInfinityPolynomial_irreducible n))

def originalAiryFirstInfinityT (n : ℕ) : OriginalAiryFirstInfinityAlgebra K n :=
  algebraMap K[X] _ X

def originalAiryFirstInfinityU (n : ℕ) : OriginalAiryFirstInfinityAlgebra K n :=
  AdjoinRoot.root _

theorem originalAiryFirstInfinity_equation (n : ℕ) :
    originalAiryFirstInfinityU (K := K) n ^ 2 +
      originalAiryFirstInfinityT n ^ originalAiryFirstInfinityWeight n *
        originalAiryFirstInfinityU n = originalAiryFirstInfinityT n := by
  have hh := AdjoinRoot.eval₂_root (originalAiryFirstInfinityPolynomial (K := K) n)
  change eval₂ (algebraMap K[X] (OriginalAiryFirstInfinityAlgebra K n))
    (originalAiryFirstInfinityU n)
    (X ^ 2 + C (X ^ originalAiryFirstInfinityWeight n) * X - C X) = 0 at hh
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    map_pow] at hh
  exact sub_eq_zero.mp hh

def originalAiryFirstInfinityOrigin (n : ℕ) :
    OriginalAiryFirstInfinityAlgebra K n →ₐ[K] K :=
  AdjoinRoot.liftAlgHom (originalAiryFirstInfinityPolynomial n) (aeval (0 : K)) 0 (by
    change eval₂ (aeval (0 : K)).toRingHom 0
      (X ^ 2 + C (X ^ originalAiryFirstInfinityWeight n) * X - C X) = 0
    simp)

theorem originalAiryFirstInfinityOrigin_T (n : ℕ) :
    originalAiryFirstInfinityOrigin (K := K) n (originalAiryFirstInfinityT n) = 0 := by
  rw [originalAiryFirstInfinityOrigin, originalAiryFirstInfinityT,
    AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of, aeval_X]

theorem originalAiryFirstInfinityOrigin_U (n : ℕ) :
    originalAiryFirstInfinityOrigin (K := K) n (originalAiryFirstInfinityU n) = 0 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem originalAiryFirstInfinityOrigin_surjective (n : ℕ) :
    Function.Surjective (originalAiryFirstInfinityOrigin (K := K) n) := by
  intro c
  exact ⟨algebraMap K _ c, (originalAiryFirstInfinityOrigin n).commutes c⟩

def originalAiryFirstInfinityIdeal (n : ℕ) : Ideal (OriginalAiryFirstInfinityAlgebra K n) :=
  RingHom.ker (originalAiryFirstInfinityOrigin n)

instance originalAiryFirstInfinityIdeal_maximal (n : ℕ) :
    (originalAiryFirstInfinityIdeal (K := K) n).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (originalAiryFirstInfinityOrigin_surjective n)

theorem originalAiryFirstInfinityIdeal_span (n : ℕ) :
    originalAiryFirstInfinityIdeal (K := K) n =
      Ideal.span {originalAiryFirstInfinityT n, originalAiryFirstInfinityU n} := by
  let J : Ideal (OriginalAiryFirstInfinityAlgebra K n) :=
    Ideal.span {originalAiryFirstInfinityT n, originalAiryFirstInfinityU n}
  have ht : originalAiryFirstInfinityT (K := K) n ∈ J := Ideal.subset_span (by simp)
  have hu : originalAiryFirstInfinityU (K := K) n ∈ J := Ideal.subset_span (by simp)
  have hh : Ideal.Quotient.mkₐ K J =
      (Algebra.ofId K (OriginalAiryFirstInfinityAlgebra K n ⧸ J)).comp
        (originalAiryFirstInfinityOrigin n) := by
    apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      change (Ideal.Quotient.mk J) (originalAiryFirstInfinityT n) =
        (Algebra.ofId K (OriginalAiryFirstInfinityAlgebra K n ⧸ J))
          (originalAiryFirstInfinityOrigin n (originalAiryFirstInfinityT n))
      rw [originalAiryFirstInfinityOrigin_T, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
    · change (Ideal.Quotient.mk J) (originalAiryFirstInfinityU n) =
        (Algebra.ofId K (OriginalAiryFirstInfinityAlgebra K n ⧸ J))
          (originalAiryFirstInfinityOrigin n (originalAiryFirstInfinityU n))
      rw [originalAiryFirstInfinityOrigin_U, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ K J x = 0
    rw [hh, AlgHom.comp_apply]
    have hx' : originalAiryFirstInfinityOrigin n x = 0 := hx
    rw [hx', map_zero]
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact originalAiryFirstInfinityOrigin_T n
    · have hx' : x = originalAiryFirstInfinityU n := Set.mem_singleton_iff.mp hx
      subst x
      exact originalAiryFirstInfinityOrigin_U n

abbrev OriginalAiryFirstInfinityLocalRing (K : Type) [Field K] [CharP K 2] (n : ℕ) :=
  Localization.AtPrime (originalAiryFirstInfinityIdeal (K := K) n)

instance originalAiryFirstInfinityLocal_domain (n : ℕ) :
    IsDomain (OriginalAiryFirstInfinityLocalRing K n) :=
  IsLocalization.isDomain_of_atPrime _ (originalAiryFirstInfinityIdeal (K := K) n)

def originalAiryFirstInfinityLocalU (n : ℕ) : OriginalAiryFirstInfinityLocalRing K n :=
  algebraMap (OriginalAiryFirstInfinityAlgebra K n) _ (originalAiryFirstInfinityU n)

def originalAiryFirstInfinityLocalT (n : ℕ) : OriginalAiryFirstInfinityLocalRing K n :=
  algebraMap (OriginalAiryFirstInfinityAlgebra K n) _ (originalAiryFirstInfinityT n)

def originalAiryFirstInfinityFactor (n : ℕ) : OriginalAiryFirstInfinityAlgebra K n :=
  1 - originalAiryFirstInfinityT n ^ (originalAiryFirstInfinityWeight n - 1) *
    originalAiryFirstInfinityU n

theorem originalAiryFirstInfinity_factorization (n : ℕ) :
    originalAiryFirstInfinityU (K := K) n ^ 2 =
      originalAiryFirstInfinityT n * originalAiryFirstInfinityFactor n := by
  have hh := originalAiryFirstInfinity_equation (K := K) n
  have hk : originalAiryFirstInfinityWeight n - 1 + 1 =
      originalAiryFirstInfinityWeight n := by simp [originalAiryFirstInfinityWeight]
  rw [← hk, pow_succ] at hh
  dsimp only [originalAiryFirstInfinityFactor]
  linear_combination hh

theorem originalAiryFirstInfinityFactor_unit (n : ℕ) :
    IsUnit (algebraMap (OriginalAiryFirstInfinityAlgebra K n)
      (OriginalAiryFirstInfinityLocalRing K n) (originalAiryFirstInfinityFactor n)) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff _ (originalAiryFirstInfinityIdeal n) _).mpr
  change originalAiryFirstInfinityOrigin n (originalAiryFirstInfinityFactor n) ≠ 0
  simp only [originalAiryFirstInfinityFactor, map_sub, map_one, map_mul, map_pow,
    originalAiryFirstInfinityOrigin_U, mul_zero, sub_zero]
  exact one_ne_zero

theorem originalAiryFirstInfinityLocal_factorization (n : ℕ) :
    originalAiryFirstInfinityLocalU (K := K) n ^ 2 =
      originalAiryFirstInfinityLocalT n *
        algebraMap (OriginalAiryFirstInfinityAlgebra K n)
          (OriginalAiryFirstInfinityLocalRing K n) (originalAiryFirstInfinityFactor n) := by
  simpa only [map_pow, map_mul, originalAiryFirstInfinityLocalU,
    originalAiryFirstInfinityLocalT] using congrArg
    (algebraMap (OriginalAiryFirstInfinityAlgebra K n) (OriginalAiryFirstInfinityLocalRing K n))
    (originalAiryFirstInfinity_factorization n)

theorem originalAiryFirstInfinityLocal_maximalIdeal (n : ℕ) :
    maximalIdeal (OriginalAiryFirstInfinityLocalRing K n) =
      Ideal.span {originalAiryFirstInfinityLocalU n} := by
  have hd : originalAiryFirstInfinityLocalU (K := K) n ∣ originalAiryFirstInfinityLocalT n := by
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp (originalAiryFirstInfinityFactor_unit (K := K) n)
    refine ⟨originalAiryFirstInfinityLocalU n * c, ?_⟩
    calc
      _ = originalAiryFirstInfinityLocalT n *
          (algebraMap (OriginalAiryFirstInfinityAlgebra K n)
            (OriginalAiryFirstInfinityLocalRing K n) (originalAiryFirstInfinityFactor n) * c) :=
        by rw [hc, mul_one]
      _ = originalAiryFirstInfinityLocalU n ^ 2 * c := by
        rw [← mul_assoc, ← originalAiryFirstInfinityLocal_factorization]
      _ = _ := by ring
  have hh : maximalIdeal (OriginalAiryFirstInfinityLocalRing K n) =
      Ideal.span {originalAiryFirstInfinityLocalT n, originalAiryFirstInfinityLocalU n} := by
    calc
      _ = Ideal.map (algebraMap (OriginalAiryFirstInfinityAlgebra K n)
          (OriginalAiryFirstInfinityLocalRing K n)) (originalAiryFirstInfinityIdeal n) :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal
          (originalAiryFirstInfinityIdeal (K := K) n) (OriginalAiryFirstInfinityLocalRing K n)).symm
      _ = Ideal.map (algebraMap (OriginalAiryFirstInfinityAlgebra K n)
          (OriginalAiryFirstInfinityLocalRing K n))
          (Ideal.span {originalAiryFirstInfinityT n, originalAiryFirstInfinityU n}) :=
        congrArg (Ideal.map (algebraMap (OriginalAiryFirstInfinityAlgebra K n)
          (OriginalAiryFirstInfinityLocalRing K n))) (originalAiryFirstInfinityIdeal_span n)
      _ = _ := by
        rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
        rfl
  rw [hh]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.mem_span_singleton.mpr hd
    · have hx' : x = originalAiryFirstInfinityLocalU n := Set.mem_singleton_iff.mp hx
      subst x
      exact Ideal.subset_span (by simp)
  · apply Ideal.span_mono
    intro x hx
    have hx' : x = originalAiryFirstInfinityLocalU n := Set.mem_singleton_iff.mp hx
    subst x
    simp

theorem originalAiryFirstInfinityLocalU_ne_zero (n : ℕ) :
    originalAiryFirstInfinityLocalU (K := K) n ≠ 0 := by
  apply (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective
    (OriginalAiryFirstInfinityAlgebra K n) (OriginalAiryFirstInfinityLocalRing K n))).mpr
  exact quadraticAdjoinRoot_root_ne_zero _ (originalAiryFirstInfinityPolynomial_monic n)
    (originalAiryFirstInfinityPolynomial_natDegree n)

instance originalAiryFirstInfinityLocal_discrete (n : ℕ) :
    IsDiscreteValuationRing (OriginalAiryFirstInfinityLocalRing K n) := by
  have hp : (maximalIdeal (OriginalAiryFirstInfinityLocalRing K n)).IsPrincipal :=
    ⟨⟨originalAiryFirstInfinityLocalU n, originalAiryFirstInfinityLocal_maximalIdeal n⟩⟩
  letI : IsPrincipalIdealRing (OriginalAiryFirstInfinityLocalRing K n) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
      (OriginalAiryFirstInfinityLocalRing K n)).out 4 0).mp hp
  refine { not_a_field' := ?_ }
  rw [originalAiryFirstInfinityLocal_maximalIdeal, ne_eq, Ideal.span_singleton_eq_bot]
  exact originalAiryFirstInfinityLocalU_ne_zero n

theorem originalAiryFirstInfinityLocal_uniformizer (n : ℕ) :
    Irreducible (originalAiryFirstInfinityLocalU (K := K) n) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (originalAiryFirstInfinityLocal_maximalIdeal n)

theorem originalAiryFirstInfinityLocalT_value (n : ℕ) :
    IsDiscreteValuationRing.addVal (OriginalAiryFirstInfinityLocalRing K n)
      (originalAiryFirstInfinityLocalT n) = 2 := by
  obtain ⟨u, hu⟩ := originalAiryFirstInfinityFactor_unit (K := K) n
  have ha : Associated (originalAiryFirstInfinityLocalT (K := K) n)
      (originalAiryFirstInfinityLocalU n ^ 2) :=
    ⟨u, by rw [hu, ← originalAiryFirstInfinityLocal_factorization]⟩
  rw [(IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr ha]
  exact (originalAiryFirstInfinityLocal_uniformizer n).addVal_pow 2

def originalAiryFirstInfinityResidueEquiv (n : ℕ) :
    ResidueField (OriginalAiryFirstInfinityLocalRing K n) ≃+* K :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal (originalAiryFirstInfinityIdeal n)
    (OriginalAiryFirstInfinityLocalRing K n)).symm.trans
      (Ideal.quotientKerAlgEquivOfSurjective
        (originalAiryFirstInfinityOrigin_surjective n)).toRingEquiv

abbrev OriginalAiryFirstASField (K : Type) [Field K] (n : ℕ) :=
  ASAlgebra (algebraMap K[X] (RatFunc K) (X ^ e n))

instance originalAiryFirstAS_irreducible (n : ℕ) :
    Fact (Irreducible (asPolynomial (algebraMap K[X] (RatFunc K) (X ^ e n)))) :=
  ⟨rational_odd_degree_AS_irreducible (X ^ e n) (by
    simpa only [natDegree_X_pow] using e_odd n)⟩

theorem originalAiryFirstAS_actual_parameter (n : ℕ) (a : K) :
    (W₂.map (algebraMap K[X] (RatFunc K)) (actualAiryParameterPhase n a)).coeff 0 =
      algebraMap K[X] (RatFunc K) (X ^ e n) := by
  simp only [actualAiryParameterPhase, Q, map_add, W₂.map_pair,
    W₂.add_coeff_zero, W₂.pair_zero_coeff, map_zero, add_zero]

def originalAiryFirstASInverseX (n : ℕ) : OriginalAiryFirstASField K n :=
  algebraMap (RatFunc K) _ (RatFunc.X⁻¹)

def originalAiryFirstASInfinityU (n : ℕ) : OriginalAiryFirstASField K n :=
  originalAiryFirstASInverseX n ^ originalAiryFirstInfinityWeight n *
    asGenerator (algebraMap K[X] (RatFunc K) (X ^ e n))

theorem originalAiryFirstASInfinity_equation (n : ℕ) :
    originalAiryFirstASInfinityU (K := K) n ^ 2 +
      originalAiryFirstASInverseX n ^ originalAiryFirstInfinityWeight n *
        originalAiryFirstASInfinityU n = originalAiryFirstASInverseX n := by
  let F := OriginalAiryFirstASField K n
  let x : F := algebraMap (RatFunc K) F RatFunc.X
  let u : F := asGenerator (algebraMap K[X] (RatFunc K) (X ^ e n))
  let k := originalAiryFirstInfinityWeight n
  have hx : x ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr RatFunc.X_ne_zero
  have hu : u ^ 2 + u = x ^ e n := by
    have hz := asGenerator_equation (algebraMap K[X] (RatFunc K) (X ^ e n))
    simpa only [map_pow, RatFunc.algebraMap_X] using hz
  have ht : (x⁻¹) ^ (2 * k) * x ^ e n = x⁻¹ := by
    rw [originalAiryFirstInfinityWeight_twice, pow_succ, inv_pow]
    calc
      (x ^ e n)⁻¹ * x⁻¹ * x ^ e n = (x ^ e n)⁻¹ * x ^ e n * x⁻¹ := by ring
      _ = x⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hx), one_mul]
  have hp : ((x⁻¹) ^ k) ^ 2 = (x⁻¹) ^ (2 * k) := by
    rw [← pow_mul, Nat.mul_comm]
  change ((algebraMap (RatFunc K) F (RatFunc.X⁻¹)) ^ k * u) ^ 2 +
    (algebraMap (RatFunc K) F (RatFunc.X⁻¹)) ^ k *
      ((algebraMap (RatFunc K) F (RatFunc.X⁻¹)) ^ k * u) =
    algebraMap (RatFunc K) F (RatFunc.X⁻¹)
  rw [map_inv₀]
  calc
    ((x⁻¹) ^ k * u) ^ 2 + (x⁻¹) ^ k * ((x⁻¹) ^ k * u) =
        ((x⁻¹) ^ k) ^ 2 * (u ^ 2 + u) := by ring
    _ = (x⁻¹) ^ (2 * k) * (x ^ e n) := by rw [hp, hu]
    _ = x⁻¹ := ht

def originalAiryFirstInfinityGenericMap (n : ℕ) :
    OriginalAiryFirstInfinityAlgebra K n →ₐ[K] OriginalAiryFirstASField K n :=
  AdjoinRoot.liftAlgHom (originalAiryFirstInfinityPolynomial n)
    (aeval (originalAiryFirstASInverseX n)) (originalAiryFirstASInfinityU n) (by
      change eval₂ (aeval (originalAiryFirstASInverseX n)).toRingHom
        (originalAiryFirstASInfinityU n)
        (X ^ 2 + C (X ^ originalAiryFirstInfinityWeight n) * X - C X) = 0
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
        eval₂_C, map_pow, aeval_X]
      change originalAiryFirstASInfinityU n ^ 2 +
        (aeval (originalAiryFirstASInverseX n) X) ^ originalAiryFirstInfinityWeight n *
          originalAiryFirstASInfinityU n - aeval (originalAiryFirstASInverseX n) X = 0
      rw [aeval_X]
      exact sub_eq_zero.mpr (originalAiryFirstASInfinity_equation n))

theorem originalAiryFirstInfinityGenericMap_T (n : ℕ) :
    originalAiryFirstInfinityGenericMap (K := K) n (originalAiryFirstInfinityT n) =
      originalAiryFirstASInverseX n := by
  rw [originalAiryFirstInfinityGenericMap, originalAiryFirstInfinityT,
    AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of, aeval_X]

theorem originalAiryFirstInfinityGenericMap_U (n : ℕ) :
    originalAiryFirstInfinityGenericMap (K := K) n (originalAiryFirstInfinityU n) =
      originalAiryFirstASInfinityU n := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem originalAiryFirstInfinityGenericMap_base (n : ℕ) (p : K[X]) :
    originalAiryFirstInfinityGenericMap (K := K) n
      (algebraMap K[X] (OriginalAiryFirstInfinityAlgebra K n) p) =
      algebraMap (RatFunc K) (OriginalAiryFirstASField K n) (aeval (RatFunc.X⁻¹) p) := by
  rw [originalAiryFirstInfinityGenericMap, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.liftAlgHom_of]
  have hh : aeval (originalAiryFirstASInverseX (K := K) n) =
      (IsScalarTower.toAlgHom K (RatFunc K) (OriginalAiryFirstASField K n)).comp
        (aeval (RatFunc.X⁻¹)) := by
    apply Polynomial.algHom_ext
    simp only [aeval_X, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
      originalAiryFirstASInverseX]
  exact congrArg (fun f : K[X] →ₐ[K] OriginalAiryFirstASField K n => f p) hh

theorem originalAiryFirstInfinityGenericMap_injective (n : ℕ) :
    Function.Injective (originalAiryFirstInfinityGenericMap (K := K) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨a, b, rfl⟩ := quadraticAdjoinRoot_exists (originalAiryFirstInfinityPolynomial n)
    (originalAiryFirstInfinityPolynomial_monic n)
    (originalAiryFirstInfinityPolynomial_natDegree n) z
  rw [map_add, map_mul, originalAiryFirstInfinityGenericMap_base,
    originalAiryFirstInfinityGenericMap_base] at hz
  change algebraMap (RatFunc K) (OriginalAiryFirstASField K n) (aeval (RatFunc.X⁻¹) a) *
      originalAiryFirstInfinityGenericMap n (originalAiryFirstInfinityU n) +
    algebraMap (RatFunc K) (OriginalAiryFirstASField K n) (aeval (RatFunc.X⁻¹) b) = 0 at hz
  rw [originalAiryFirstInfinityGenericMap_U, originalAiryFirstASInfinityU,
    originalAiryFirstASInverseX] at hz
  have he : algebraMap (RatFunc K) (OriginalAiryFirstASField K n)
      (aeval (RatFunc.X⁻¹) a * (RatFunc.X⁻¹) ^ originalAiryFirstInfinityWeight n) *
      asGenerator (algebraMap K[X] (RatFunc K) (X ^ e n)) +
      algebraMap (RatFunc K) (OriginalAiryFirstASField K n) (aeval (RatFunc.X⁻¹) b) = 0 := by
    simpa only [map_mul, map_pow, mul_assoc] using hz
  obtain ⟨ha, hb⟩ := quadraticAdjoinRoot_linear_eq_zero _
    (asPolynomial_monic _) (asPolynomial_natDegree _) _ _ he
  have ha' : aeval (RatFunc.X⁻¹) a = 0 := (mul_eq_zero.mp ha).resolve_right
    (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
  have hti : Function.Injective (aeval (RatFunc.X⁻¹) : K[X] →ₐ[K] RatFunc K) := by
    apply transcendental_iff_injective.mp
    rw [Transcendental, IsAlgebraic.inv_iff]
    exact RatFunc.transcendental_X
  have ha0 : a = 0 := hti (ha'.trans (map_zero _).symm)
  have hb0 : b = 0 := hti (hb.trans (map_zero _).symm)
  simp only [ha0, hb0, map_zero, zero_mul, add_zero]

end Suzuki
