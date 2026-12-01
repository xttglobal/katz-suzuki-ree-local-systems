/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryFirstInfinityDVR
import Mathlib.RingTheory.Localization.FractionRing

/-! The first infinity chart has precisely the original rational first
AS function field. Surjectivity is derived from its coordinate images,
rational fractions and quadratic normal forms. -/
noncomputable section
namespace Suzuki
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAiryFirstInfinityFractionMap (n : ℕ) :
    FractionRing (OriginalAiryFirstInfinityAlgebra K n) →+* OriginalAiryFirstASField K n :=
  IsFractionRing.lift (g := (originalAiryFirstInfinityGenericMap n).toRingHom)
    (originalAiryFirstInfinityGenericMap_injective n)

theorem originalAiryFirstInfinityFractionMap_algebraMap (n : ℕ)
    (x : OriginalAiryFirstInfinityAlgebra K n) :
    originalAiryFirstInfinityFractionMap n
      (algebraMap (OriginalAiryFirstInfinityAlgebra K n) _ x) =
      originalAiryFirstInfinityGenericMap n x :=
  IsFractionRing.lift_algebraMap (g := (originalAiryFirstInfinityGenericMap n).toRingHom)
    (originalAiryFirstInfinityGenericMap_injective n) x

theorem originalAiryFirstInfinityFractionMap_surjective (n : ℕ) :
    Function.Surjective (originalAiryFirstInfinityFractionMap (K := K) n) := by
  let A := OriginalAiryFirstInfinityAlgebra K n
  let F := OriginalAiryFirstASField K n
  let f : FractionRing A →+* F := originalAiryFirstInfinityFractionMap n
  let H : Subfield F := f.fieldRange
  let x : F := algebraMap (RatFunc K) F RatFunc.X
  let t : F := originalAiryFirstASInverseX n
  let u : F := asGenerator (algebraMap K[X] (RatFunc K) (X ^ e n))
  have HC : ∀ c : K, algebraMap K F c ∈ H := by
    intro c
    refine ⟨algebraMap A (FractionRing A) (algebraMap K A c), ?_⟩
    change originalAiryFirstInfinityFractionMap n
      (algebraMap A (FractionRing A) (algebraMap K A c)) = _
    rw [originalAiryFirstInfinityFractionMap_algebraMap, AlgHom.commutes]
  have ht : t ∈ H := by
    refine ⟨algebraMap A (FractionRing A) (originalAiryFirstInfinityT n), ?_⟩
    exact (originalAiryFirstInfinityFractionMap_algebraMap n _).trans
      (originalAiryFirstInfinityGenericMap_T n)
  have hx : x ∈ H := by
    have hh := H.inv_mem ht
    simpa only [t, originalAiryFirstASInverseX, ← map_inv₀, inv_inv] using hh
  have htu : t ^ originalAiryFirstInfinityWeight n * u ∈ H := by
    refine ⟨algebraMap A (FractionRing A) (originalAiryFirstInfinityU n), ?_⟩
    exact (originalAiryFirstInfinityFractionMap_algebraMap n _).trans
      (originalAiryFirstInfinityGenericMap_U n)
  have ht₀ : t ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr
    (inv_ne_zero RatFunc.X_ne_zero)
  have hu : u ∈ H := by
    have hh := H.div_mem htu (H.pow_mem ht (originalAiryFirstInfinityWeight n))
    simpa only [mul_div_cancel_left₀ u (pow_ne_zero _ ht₀)] using hh
  have hpol : ∀ p : K[X], algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p) ∈ H := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using H.add_mem hp hq
    | monomial i c =>
      let m : RatFunc K →+* F := algebraMap (RatFunc K) F
      have hc : m (RatFunc.C c) ∈ H := by
        change algebraMap K F c ∈ H
        exact HC c
      have hm := congrArg m (RatFunc.algebraMap_monomial i c)
      have hp : m (RatFunc.X ^ i) = x ^ i := map_pow m RatFunc.X i
      have he : m (algebraMap K[X] (RatFunc K) (monomial i c)) =
          m (RatFunc.C c) * x ^ i :=
        hm.trans ((map_mul m (RatFunc.C c) (RatFunc.X ^ i)).trans
          (congrArg (fun z : F => m (RatFunc.C c) * z) hp))
      exact he.symm ▸ H.mul_mem hc (H.pow_mem hx i)
  have hrat : ∀ r : RatFunc K, algebraMap (RatFunc K) F r ∈ H := by
    intro r
    obtain ⟨p, q, _, he⟩ := IsFractionRing.div_surjective K[X] r
    rw [← he, map_div₀]
    exact H.div_mem (hpol p) (hpol q)
  intro z
  obtain ⟨a, b, he⟩ := quadraticAdjoinRoot_exists
    (asPolynomial (algebraMap K[X] (RatFunc K) (X ^ e n)))
    (asPolynomial_monic _) (asPolynomial_natDegree _) z
  have hz : z ∈ H := by
    rw [he]
    exact H.add_mem (H.mul_mem (hrat a) hu) (hrat b)
  exact hz

def originalAiryFirstInfinityFunctionFieldEquiv (n : ℕ) :
    FractionRing (OriginalAiryFirstInfinityAlgebra K n) ≃+* OriginalAiryFirstASField K n :=
  RingEquiv.ofBijective (originalAiryFirstInfinityFractionMap n)
    ⟨(originalAiryFirstInfinityFractionMap n).injective,
      originalAiryFirstInfinityFractionMap_surjective n⟩

theorem originalAiryFirstInfinityFunctionFieldEquiv_coordinates (n : ℕ) :
    originalAiryFirstInfinityFunctionFieldEquiv n
      (algebraMap (OriginalAiryFirstInfinityAlgebra K n) _ (originalAiryFirstInfinityT n)) =
        algebraMap (RatFunc K) (OriginalAiryFirstASField K n) (RatFunc.X⁻¹) ∧
    originalAiryFirstInfinityFunctionFieldEquiv n
      (algebraMap (OriginalAiryFirstInfinityAlgebra K n) _ (originalAiryFirstInfinityU n)) =
        originalAiryFirstASInverseX n ^ originalAiryFirstInfinityWeight n *
          asGenerator (algebraMap K[X] (RatFunc K) (X ^ e n)) :=
  ⟨(originalAiryFirstInfinityFractionMap_algebraMap n _).trans
      (originalAiryFirstInfinityGenericMap_T n),
    (originalAiryFirstInfinityFractionMap_algebraMap n _).trans
      (originalAiryFirstInfinityGenericMap_U n)⟩

end Suzuki
