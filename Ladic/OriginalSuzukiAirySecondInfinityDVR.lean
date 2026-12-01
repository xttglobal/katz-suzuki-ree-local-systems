/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryFirstInfinityDVR
import Mathlib.RingTheory.Localization.FractionRing

/-! The second ramified order following the shifted original Airy
equation. Its constant coefficient is U times a constructed unit; the
origin-local ring is a second DVR with unchanged residue field.
Identification with the original full function field is a further step. -/
noncomputable section
namespace Suzuki
open Polynomial IsLocalRing
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAirySecondInfinityPole (n : ℕ) : ℕ := (2 * h n + 1) * e n
def originalAirySecondInfinityWeight (n : ℕ) : ℕ := h n * e n + originalAiryFirstInfinityWeight n

theorem originalAirySecondInfinityWeight_twice (n : ℕ) :
    2 * originalAirySecondInfinityWeight n = originalAirySecondInfinityPole n + 1 := by
  have hk := originalAiryFirstInfinityWeight_twice n
  dsimp only [originalAirySecondInfinityWeight, originalAirySecondInfinityPole]
  nlinarith

private theorem secondInfinity_positive_exponents (n : ℕ) :
    0 < h n * e n ∧ 0 < originalAirySecondInfinityPole n - 2 ∧
      0 < originalAirySecondInfinityWeight n := by
  have hh := h_pos n
  have he := e_pos n
  dsimp only [originalAirySecondInfinityPole, originalAirySecondInfinityWeight,
    originalAiryFirstInfinityWeight]
  have hp : 3 ≤ (2 * h n + 1) * e n := by
    calc
      3 = (2 * 1 + 1) * 1 := by decide
      _ ≤ (2 * h n + 1) * e n := Nat.mul_le_mul (by omega) (by omega)
  have hhe : 0 < h n * e n := Nat.mul_pos hh he
  omega

def originalAiryFirstInfinityLocalQ (n : ℕ) : OriginalAiryFirstInfinityLocalRing K n :=
  algebraMap (OriginalAiryFirstInfinityAlgebra K n) _ (originalAiryFirstInfinityFactor n)

private theorem firstInfinity_residueU (n : ℕ) :
    residue (OriginalAiryFirstInfinityLocalRing K n) (originalAiryFirstInfinityLocalU n) = 0 := by
  apply (residue_eq_zero_iff _).mpr
  rw [originalAiryFirstInfinityLocal_maximalIdeal]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem firstInfinity_residueQ (n : ℕ) :
    residue (OriginalAiryFirstInfinityLocalRing K n) (originalAiryFirstInfinityLocalQ n) = 1 := by
  change residue (OriginalAiryFirstInfinityLocalRing K n)
    (algebraMap (OriginalAiryFirstInfinityAlgebra K n) _
      (1 - originalAiryFirstInfinityT n ^ (originalAiryFirstInfinityWeight n - 1) *
        originalAiryFirstInfinityU n)) = 1
  simp only [map_sub, map_one, map_mul, map_pow]
  change 1 - residue (OriginalAiryFirstInfinityLocalRing K n)
    (originalAiryFirstInfinityLocalT n) ^ (originalAiryFirstInfinityWeight n - 1) *
      residue (OriginalAiryFirstInfinityLocalRing K n) (originalAiryFirstInfinityLocalU n) = 1
  rw [firstInfinity_residueU, mul_zero, sub_zero]

def originalAirySecondInfinityUnit (n : ℕ) (a : K) : OriginalAiryFirstInfinityLocalRing K n :=
  originalAiryFirstInfinityLocalQ n ^ (originalAiryFirstInfinityWeight n * (2 * h n + 1)) +
    originalAiryFirstInfinityLocalU n ^ (h n * e n) *
      originalAiryFirstInfinityLocalQ n ^ (originalAiryFirstInfinityWeight n * (h n + 1)) +
    algebraMap K (OriginalAiryFirstInfinityLocalRing K n) a *
      originalAiryFirstInfinityLocalU n ^ (originalAirySecondInfinityPole n - 2) *
        originalAiryFirstInfinityLocalQ n

theorem originalAirySecondInfinityUnit_residue (n : ℕ) (a : K) :
    residue (OriginalAiryFirstInfinityLocalRing K n) (originalAirySecondInfinityUnit n a) = 1 := by
  obtain ⟨he, hm, hj⟩ := secondInfinity_positive_exponents n
  simp only [originalAirySecondInfinityUnit, map_add, map_mul, map_pow,
    firstInfinity_residueU, firstInfinity_residueQ, one_pow,
    zero_pow he.ne', zero_pow hm.ne', mul_zero, zero_mul, add_zero]

theorem originalAirySecondInfinityUnit_isUnit (n : ℕ) (a : K) :
    IsUnit (originalAirySecondInfinityUnit (K := K) n a) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [originalAirySecondInfinityUnit_residue]
  exact one_ne_zero

def originalAirySecondInfinityPolynomial (n : ℕ) (a : K) :
    (OriginalAiryFirstInfinityLocalRing K n)[X] :=
  X ^ 2 + C (originalAiryFirstInfinityLocalU n ^ originalAirySecondInfinityWeight n) * X -
    C (originalAiryFirstInfinityLocalU n * originalAirySecondInfinityUnit n a)

theorem originalAirySecondInfinityPolynomial_monic (n : ℕ) (a : K) :
    (originalAirySecondInfinityPolynomial n a).Monic := by
  rw [originalAirySecondInfinityPolynomial, add_sub_assoc, sub_eq_add_neg, ← map_neg]
  exact monic_X_pow_add degree_linear_lt

theorem originalAirySecondInfinityPolynomial_natDegree (n : ℕ) (a : K) :
    (originalAirySecondInfinityPolynomial n a).natDegree = 2 := by
  simpa only [originalAirySecondInfinityPolynomial, C_1, one_mul, map_neg,
    ← sub_eq_add_neg] using
    (natDegree_quadratic (a := (1 : OriginalAiryFirstInfinityLocalRing K n))
      (b := originalAiryFirstInfinityLocalU n ^ originalAirySecondInfinityWeight n)
      (c := -(originalAiryFirstInfinityLocalU n * originalAirySecondInfinityUnit n a)) one_ne_zero)

theorem originalAirySecondInfinityPolynomial_eisenstein (n : ℕ) (a : K) :
    (originalAirySecondInfinityPolynomial n a).IsEisensteinAt
      (maximalIdeal (OriginalAiryFirstInfinityLocalRing K n)) := by
  let R := OriginalAiryFirstInfinityLocalRing K n
  let U : R := originalAiryFirstInfinityLocalU n
  let c : R := originalAirySecondInfinityUnit n a
  have hU : Irreducible U := originalAiryFirstInfinityLocal_uniformizer n
  have hc : IsUnit c := originalAirySecondInfinityUnit_isUnit n a
  have hc₀ : (originalAirySecondInfinityPolynomial n a).coeff 0 = -(U * c) := by
    simp [originalAirySecondInfinityPolynomial, U, c]
  have hc₁ : (originalAirySecondInfinityPolynomial n a).coeff 1 =
      U ^ originalAirySecondInfinityWeight n := by
    simp [originalAirySecondInfinityPolynomial, U]
    rw [← map_pow, coeff_C_zero]
  refine (originalAirySecondInfinityPolynomial_monic n a).isEisensteinAt_of_mem_of_notMem
    (maximalIdeal.isMaximal R).ne_top ?_ ?_
  · intro i hi
    rw [originalAirySecondInfinityPolynomial_natDegree] at hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · rw [hc₀, Ideal.neg_mem_iff]
      exact (maximalIdeal R).mul_mem_right c
        ((residue_eq_zero_iff U).mp (firstInfinity_residueU n))
    · rw [hc₁]
      exact (maximalIdeal R).pow_mem_of_mem
        ((residue_eq_zero_iff U).mp (firstInfinity_residueU n)) _
        (secondInfinity_positive_exponents n).2.2
  · rw [hc₀, Ideal.neg_mem_iff, originalAiryFirstInfinityLocal_maximalIdeal,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two]
    intro hd
    have hdc : U ∣ c := (mul_dvd_mul_iff_left hU.ne_zero).mp hd
    exact hU.not_isUnit (isUnit_of_dvd_unit hdc hc)

abbrev OriginalAirySecondInfinityAlgebra (K : Type) [Field K] [CharP K 2] (n : ℕ) (a : K) :=
  AdjoinRoot (originalAirySecondInfinityPolynomial n a)

instance originalAirySecondInfinityAlgebra_domain (n : ℕ) (a : K) :
    IsDomain (OriginalAirySecondInfinityAlgebra K n a) := by
  have hi := (originalAirySecondInfinityPolynomial_eisenstein n a).irreducible
    (inferInstance : (maximalIdeal (OriginalAiryFirstInfinityLocalRing K n)).IsPrime)
    (originalAirySecondInfinityPolynomial_monic n a).isPrimitive
    (by rw [originalAirySecondInfinityPolynomial_natDegree]; decide)
  exact AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp hi)

def originalAirySecondInfinityV (n : ℕ) (a : K) : OriginalAirySecondInfinityAlgebra K n a :=
  AdjoinRoot.root _

def originalAirySecondInfinityOrigin (n : ℕ) (a : K) :
    OriginalAirySecondInfinityAlgebra K n a →+*
      ResidueField (OriginalAiryFirstInfinityLocalRing K n) :=
  AdjoinRoot.lift (f := originalAirySecondInfinityPolynomial n a)
    (residue (OriginalAiryFirstInfinityLocalRing K n)) 0 (by
      simp only [originalAirySecondInfinityPolynomial, eval₂_sub, eval₂_add,
        eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, map_mul,
        firstInfinity_residueU, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, zero_mul, zero_add, sub_self])

theorem originalAirySecondInfinityOrigin_base (n : ℕ) (a : K)
    (x : OriginalAiryFirstInfinityLocalRing K n) :
    originalAirySecondInfinityOrigin n a
      (algebraMap (OriginalAiryFirstInfinityLocalRing K n)
        (OriginalAirySecondInfinityAlgebra K n a) x) =
      residue (OriginalAiryFirstInfinityLocalRing K n) x := by
  rw [originalAirySecondInfinityOrigin, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem originalAirySecondInfinityOrigin_root (n : ℕ) (a : K) :
    originalAirySecondInfinityOrigin n a (originalAirySecondInfinityV n a) = 0 :=
  AdjoinRoot.lift_root _

theorem originalAirySecondInfinityOrigin_surjective (n : ℕ) (a : K) :
    Function.Surjective (originalAirySecondInfinityOrigin n a) := by
  intro z
  obtain ⟨x, hx⟩ := residue_surjective (R := OriginalAiryFirstInfinityLocalRing K n) z
  exact ⟨algebraMap (OriginalAiryFirstInfinityLocalRing K n) _ x,
    (originalAirySecondInfinityOrigin_base n a x).trans hx⟩

def originalAirySecondInfinityIdeal (n : ℕ) (a : K) :
    Ideal (OriginalAirySecondInfinityAlgebra K n a) :=
  RingHom.ker (originalAirySecondInfinityOrigin n a)

instance originalAirySecondInfinityIdeal_maximal (n : ℕ) (a : K) :
    (originalAirySecondInfinityIdeal n a).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (originalAirySecondInfinityOrigin_surjective n a)

theorem originalAirySecondInfinityIdeal_span (n : ℕ) (a : K) :
    originalAirySecondInfinityIdeal n a = Ideal.span {
      algebraMap (OriginalAiryFirstInfinityLocalRing K n) (OriginalAirySecondInfinityAlgebra K n a)
        (originalAiryFirstInfinityLocalU n), originalAirySecondInfinityV n a} := by
  let R := OriginalAiryFirstInfinityLocalRing K n
  let A := OriginalAirySecondInfinityAlgebra K n a
  let m := algebraMap R A
  let U : R := originalAiryFirstInfinityLocalU n
  let V : A := originalAirySecondInfinityV n a
  let J : Ideal A := Ideal.span {m U, V}
  have hδ : m U ∈ J := Ideal.subset_span (by simp)
  have hV : V ∈ J := Ideal.subset_span (by simp)
  apply le_antisymm
  · intro z hz
    obtain ⟨b, c, rfl⟩ := quadraticAdjoinRoot_exists (originalAirySecondInfinityPolynomial n a)
      (originalAirySecondInfinityPolynomial_monic n a)
      (originalAirySecondInfinityPolynomial_natDegree n a) z
    have hc : residue R c = 0 := by
      change originalAirySecondInfinityOrigin n a (m b * V + m c) = 0 at hz
      have hb : originalAirySecondInfinityOrigin n a (m b) = residue R b :=
        originalAirySecondInfinityOrigin_base n a b
      have hb' : originalAirySecondInfinityOrigin n a (m c) = residue R c :=
        originalAirySecondInfinityOrigin_base n a c
      have hv : originalAirySecondInfinityOrigin n a V = 0 :=
        originalAirySecondInfinityOrigin_root n a
      simpa only [map_add, map_mul, hb, hb', hv, mul_zero, zero_add] using hz
    have hd : U ∣ c := by
      apply Ideal.mem_span_singleton.mp
      rw [← originalAiryFirstInfinityLocal_maximalIdeal]
      exact (residue_eq_zero_iff c).mp hc
    obtain ⟨d, hd⟩ := hd
    change m b * V + m c ∈ J
    rw [hd, map_mul]
    exact J.add_mem (J.mul_mem_left _ hV) (J.mul_mem_right _ hδ)
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · change originalAirySecondInfinityOrigin n a (m U) = 0
      rw [originalAirySecondInfinityOrigin_base, firstInfinity_residueU]
    · have hz' : z = V := Set.mem_singleton_iff.mp hz
      subst z
      exact originalAirySecondInfinityOrigin_root n a

abbrev OriginalAirySecondInfinityLocalRing (K : Type) [Field K] [CharP K 2] (n : ℕ) (a : K) :=
  Localization.AtPrime (originalAirySecondInfinityIdeal n a)

instance originalAirySecondInfinityLocal_domain (n : ℕ) (a : K) :
    IsDomain (OriginalAirySecondInfinityLocalRing K n a) :=
  IsLocalization.isDomain_of_atPrime _ (originalAirySecondInfinityIdeal n a)

def originalAirySecondInfinityLocalV (n : ℕ) (a : K) : OriginalAirySecondInfinityLocalRing K n a :=
  algebraMap (OriginalAirySecondInfinityAlgebra K n a) _ (originalAirySecondInfinityV n a)

def originalAirySecondInfinityLocalU (n : ℕ) (a : K) : OriginalAirySecondInfinityLocalRing K n a :=
  algebraMap (OriginalAirySecondInfinityAlgebra K n a) _
    (algebraMap (OriginalAiryFirstInfinityLocalRing K n)
      (OriginalAirySecondInfinityAlgebra K n a) (originalAiryFirstInfinityLocalU n))

def originalAirySecondInfinityFactor (n : ℕ) (a : K) : OriginalAirySecondInfinityAlgebra K n a :=
  algebraMap (OriginalAiryFirstInfinityLocalRing K n) _ (originalAirySecondInfinityUnit n a) -
    algebraMap (OriginalAiryFirstInfinityLocalRing K n) _
      (originalAiryFirstInfinityLocalU n ^ (originalAirySecondInfinityWeight n - 1)) *
        originalAirySecondInfinityV n a

theorem originalAirySecondInfinity_factorization (n : ℕ) (a : K) :
    originalAirySecondInfinityV n a ^ 2 =
      algebraMap (OriginalAiryFirstInfinityLocalRing K n)
        (OriginalAirySecondInfinityAlgebra K n a) (originalAiryFirstInfinityLocalU n) *
          originalAirySecondInfinityFactor n a := by
  have hh := AdjoinRoot.eval₂_root (originalAirySecondInfinityPolynomial n a)
  change eval₂ (algebraMap (OriginalAiryFirstInfinityLocalRing K n)
    (OriginalAirySecondInfinityAlgebra K n a)) (originalAirySecondInfinityV n a)
    (X ^ 2 + C (originalAiryFirstInfinityLocalU n ^ originalAirySecondInfinityWeight n) * X -
      C (originalAiryFirstInfinityLocalU n * originalAirySecondInfinityUnit n a)) = 0 at hh
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    map_mul, map_pow] at hh
  have hj : originalAirySecondInfinityWeight n - 1 + 1 = originalAirySecondInfinityWeight n :=
    Nat.sub_add_cancel (secondInfinity_positive_exponents n).2.2
  rw [← hj, pow_succ] at hh
  dsimp only [originalAirySecondInfinityFactor]
  rw [map_pow]
  linear_combination hh

theorem originalAirySecondInfinityFactor_unit (n : ℕ) (a : K) :
    IsUnit (algebraMap (OriginalAirySecondInfinityAlgebra K n a)
      (OriginalAirySecondInfinityLocalRing K n a) (originalAirySecondInfinityFactor n a)) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff _ (originalAirySecondInfinityIdeal n a) _).mpr
  change originalAirySecondInfinityOrigin n a (originalAirySecondInfinityFactor n a) ≠ 0
  simp only [originalAirySecondInfinityFactor, map_sub, map_mul,
    originalAirySecondInfinityOrigin_base, originalAirySecondInfinityOrigin_root,
    originalAirySecondInfinityUnit_residue, mul_zero, sub_zero]
  exact one_ne_zero

theorem originalAirySecondInfinityLocal_factorization (n : ℕ) (a : K) :
    originalAirySecondInfinityLocalV n a ^ 2 = originalAirySecondInfinityLocalU n a *
      algebraMap (OriginalAirySecondInfinityAlgebra K n a)
        (OriginalAirySecondInfinityLocalRing K n a) (originalAirySecondInfinityFactor n a) := by
  simpa only [map_pow, map_mul, originalAirySecondInfinityLocalV,
    originalAirySecondInfinityLocalU] using congrArg
    (algebraMap (OriginalAirySecondInfinityAlgebra K n a) (OriginalAirySecondInfinityLocalRing K n a))
    (originalAirySecondInfinity_factorization n a)

theorem originalAirySecondInfinityLocal_maximalIdeal (n : ℕ) (a : K) :
    maximalIdeal (OriginalAirySecondInfinityLocalRing K n a) =
      Ideal.span {originalAirySecondInfinityLocalV n a} := by
  let A := OriginalAirySecondInfinityAlgebra K n a
  let L := OriginalAirySecondInfinityLocalRing K n a
  let m := algebraMap A L
  have hd : originalAirySecondInfinityLocalV n a ∣ originalAirySecondInfinityLocalU n a := by
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp (originalAirySecondInfinityFactor_unit n a)
    refine ⟨originalAirySecondInfinityLocalV n a * c, ?_⟩
    calc
      _ = originalAirySecondInfinityLocalU n a *
          (m (originalAirySecondInfinityFactor n a) * c) := by rw [hc, mul_one]
      _ = originalAirySecondInfinityLocalV n a ^ 2 * c := by
        rw [← mul_assoc, ← originalAirySecondInfinityLocal_factorization]
      _ = _ := by ring
  have hh : maximalIdeal L =
      Ideal.span {originalAirySecondInfinityLocalU n a, originalAirySecondInfinityLocalV n a} := by
    calc
      _ = Ideal.map m (originalAirySecondInfinityIdeal n a) :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal (originalAirySecondInfinityIdeal n a) L).symm
      _ = Ideal.map m (Ideal.span {
          algebraMap (OriginalAiryFirstInfinityLocalRing K n) A (originalAiryFirstInfinityLocalU n),
          originalAirySecondInfinityV n a}) :=
        congrArg (Ideal.map m) (originalAirySecondInfinityIdeal_span n a)
      _ = _ := by rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]; rfl
  rw [hh]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.mem_span_singleton.mpr hd
    · have hx' : x = originalAirySecondInfinityLocalV n a := Set.mem_singleton_iff.mp hx
      subst x
      exact Ideal.subset_span (by simp)
  · apply Ideal.span_mono
    intro x hx
    have hx' : x = originalAirySecondInfinityLocalV n a := Set.mem_singleton_iff.mp hx
    subst x
    simp

theorem originalAirySecondInfinityLocalV_ne_zero (n : ℕ) (a : K) :
    originalAirySecondInfinityLocalV n a ≠ 0 := by
  apply (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective
    (OriginalAirySecondInfinityAlgebra K n a) (OriginalAirySecondInfinityLocalRing K n a))).mpr
  exact quadraticAdjoinRoot_root_ne_zero _ (originalAirySecondInfinityPolynomial_monic n a)
    (originalAirySecondInfinityPolynomial_natDegree n a)

instance originalAirySecondInfinityLocal_discrete (n : ℕ) (a : K) :
    IsDiscreteValuationRing (OriginalAirySecondInfinityLocalRing K n a) := by
  have hp : (maximalIdeal (OriginalAirySecondInfinityLocalRing K n a)).IsPrincipal :=
    ⟨⟨originalAirySecondInfinityLocalV n a, originalAirySecondInfinityLocal_maximalIdeal n a⟩⟩
  letI : IsPrincipalIdealRing (OriginalAirySecondInfinityLocalRing K n a) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
      (OriginalAirySecondInfinityLocalRing K n a)).out 4 0).mp hp
  refine { not_a_field' := ?_ }
  rw [originalAirySecondInfinityLocal_maximalIdeal, ne_eq, Ideal.span_singleton_eq_bot]
  exact originalAirySecondInfinityLocalV_ne_zero n a

theorem originalAirySecondInfinityLocal_uniformizer (n : ℕ) (a : K) :
    Irreducible (originalAirySecondInfinityLocalV n a) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (originalAirySecondInfinityLocal_maximalIdeal n a)

theorem originalAirySecondInfinityLocalU_value (n : ℕ) (a : K) :
    IsDiscreteValuationRing.addVal (OriginalAirySecondInfinityLocalRing K n a)
      (originalAirySecondInfinityLocalU n a) = 2 := by
  obtain ⟨u, hu⟩ := originalAirySecondInfinityFactor_unit n a
  have ha : Associated (originalAirySecondInfinityLocalU n a)
      (originalAirySecondInfinityLocalV n a ^ 2) :=
    ⟨u, by rw [hu, ← originalAirySecondInfinityLocal_factorization]⟩
  rw [(IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr ha]
  exact (originalAirySecondInfinityLocal_uniformizer n a).addVal_pow 2

def originalAirySecondInfinityResidueEquiv (n : ℕ) (a : K) :
    ResidueField (OriginalAirySecondInfinityLocalRing K n a) ≃+* K :=
  ((IsLocalization.AtPrime.equivQuotMaximalIdeal (originalAirySecondInfinityIdeal n a)
    (OriginalAirySecondInfinityLocalRing K n a)).symm.trans
      (RingHom.quotientKerEquivOfSurjective (originalAirySecondInfinityOrigin_surjective n a))).trans
        (originalAiryFirstInfinityResidueEquiv n)

private theorem scaleDivisionPowers {F : Type} [Field F]
    (d q : F) (hd : d ≠ 0) (b k i s : ℕ) :
    d ^ (b * i + s) * (q ^ k / d ^ b) ^ i = q ^ (k * i) * d ^ s := by
  simp only [div_pow, ← pow_mul, pow_add]
  field_simp [hd] <;> ring

theorem originalAirySecondInfinity_scaledParameter (n : ℕ) (a : K) :
    let R := OriginalAiryFirstInfinityLocalRing K n
    let F := FractionRing R
    let m := algebraMap R F
    let d := m (originalAiryFirstInfinityLocalU n)
    let q := m (originalAiryFirstInfinityLocalQ n)
    let u := q ^ originalAiryFirstInfinityWeight n / d ^ e n
    let x := q / d ^ 2
    d ^ (originalAirySecondInfinityPole n + 1) *
      (u ^ (h n + 1) + u ^ (2 * h n + 1) + m (algebraMap K R a) * x) =
      d * m (originalAirySecondInfinityUnit n a) := by
  let R := OriginalAiryFirstInfinityLocalRing K n
  let F := FractionRing R
  let m := algebraMap R F
  let d : F := m (originalAiryFirstInfinityLocalU n)
  let q : F := m (originalAiryFirstInfinityLocalQ n)
  let k := originalAiryFirstInfinityWeight n
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (originalAiryFirstInfinityLocalU_ne_zero n)
  have hm : 3 ≤ originalAirySecondInfinityPole n := by
    have hp := (secondInfinity_positive_exponents n).2.1
    omega
  have h₁ : originalAirySecondInfinityPole n + 1 = e n * (h n + 1) + (h n * e n + 1) := by
    dsimp only [originalAirySecondInfinityPole]
    ring
  have h₂ : originalAirySecondInfinityPole n + 1 = e n * (2 * h n + 1) + 1 := by
    dsimp only [originalAirySecondInfinityPole]
    ring
  have h₃ : originalAirySecondInfinityPole n + 1 = 2 * 1 + (originalAirySecondInfinityPole n - 1) := by
    omega
  have ht₁ : d ^ (originalAirySecondInfinityPole n + 1) * (q ^ k / d ^ e n) ^ (h n + 1) =
      q ^ (k * (h n + 1)) * d ^ (h n * e n + 1) := by
    rw [h₁]
    exact scaleDivisionPowers d q hd (e n) k (h n + 1) (h n * e n + 1)
  have ht₂ : d ^ (originalAirySecondInfinityPole n + 1) * (q ^ k / d ^ e n) ^ (2 * h n + 1) =
      q ^ (k * (2 * h n + 1)) * d := by
    rw [h₂]
    simpa only [pow_one] using scaleDivisionPowers d q hd (e n) k (2 * h n + 1) 1
  have ht₃ : d ^ (originalAirySecondInfinityPole n + 1) * (q / d ^ 2) =
      q * d ^ (originalAirySecondInfinityPole n - 1) := by
    rw [h₃]
    simpa only [mul_one, pow_one] using
      scaleDivisionPowers d q hd 2 1 1 (originalAirySecondInfinityPole n - 1)
  change d ^ (originalAirySecondInfinityPole n + 1) *
    ((q ^ k / d ^ e n) ^ (h n + 1) + (q ^ k / d ^ e n) ^ (2 * h n + 1) +
      m (algebraMap K R a) * (q / d ^ 2)) = d * m (originalAirySecondInfinityUnit n a)
  rw [mul_add, mul_add, ht₁, ht₂,
    show d ^ (originalAirySecondInfinityPole n + 1) * (m (algebraMap K R a) * (q / d ^ 2)) =
      m (algebraMap K R a) * (d ^ (originalAirySecondInfinityPole n + 1) * (q / d ^ 2)) by ring,
    ht₃]
  have hs : originalAirySecondInfinityPole n - 1 = originalAirySecondInfinityPole n - 2 + 1 := by
    omega
  rw [hs, pow_succ, pow_succ]
  simp only [originalAirySecondInfinityUnit, map_add, map_mul, map_pow]
  change q ^ (k * (h n + 1)) * (d ^ (h n * e n) * d) +
    q ^ (k * (2 * h n + 1)) * d + m (algebraMap K R a) * (q * (d ^ (originalAirySecondInfinityPole n - 2) * d)) =
    d * (q ^ (k * (2 * h n + 1)) + d ^ (h n * e n) * q ^ (k * (h n + 1)) +
      m (algebraMap K R a) * d ^ (originalAirySecondInfinityPole n - 2) * q)
  ring

end Suzuki
