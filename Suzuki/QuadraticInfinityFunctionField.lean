/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityLocalRing
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The fraction field of the infinity chart is the explicit quadratic
generic field. The comparison identifies both infinity coordinates.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

attribute [local instance] quadraticInfinityAlgebra_isDomain quadraticASGenericField

noncomputable def quadraticInfinityFractionMap (n : ℕ) :
    FractionRing (QuadraticInfinityAlgebra K n) →ₐ[K] QuadraticASGeneric K n :=
  IsFractionRing.liftAlgHom (quadraticInfinityGenericMap_injective n)

theorem quadraticInfinityFractionMap_base (n : ℕ) (x : QuadraticInfinityAlgebra K n) :
    quadraticInfinityFractionMap n (algebraMap _ (FractionRing (QuadraticInfinityAlgebra K n)) x) =
      quadraticInfinityGenericMap n x :=
  IsFractionRing.lift_algebraMap (quadraticInfinityGenericMap_injective n) x

theorem quadraticASGenericU_aeval (n : ℕ) (p : K[X]) :
    aeval (quadraticASGenericU (K := K) n) p =
      algebraMap (RatFunc K) (QuadraticASGeneric K n) (algebraMap K[X] (RatFunc K) p) := by
  have hh : aeval (quadraticASGenericU (K := K) n) =
      (IsScalarTower.toAlgHom K (RatFunc K) (QuadraticASGeneric K n)).comp
        (IsScalarTower.toAlgHom K K[X] (RatFunc K)) := by
    apply Polynomial.algHom_ext
    simp only [aeval_X, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
      RatFunc.algebraMap_X, quadraticASGenericU]
  exact congrArg (fun f : K[X] →ₐ[K] QuadraticASGeneric K n => f p) hh

theorem quadraticInfinityFractionMap_surjective (n : ℕ) :
    Function.Surjective (quadraticInfinityFractionMap (K := K) n) := by
  let S := (quadraticInfinityFractionMap (K := K) n).fieldRange
  have hz : quadraticASInfinityZ (K := K) n ∈ S :=
    ⟨algebraMap _ (FractionRing (QuadraticInfinityAlgebra K n)) (quadraticInfinityZ n),
      (quadraticInfinityFractionMap_base n _).trans (quadraticInfinityGenericMap_Z n)⟩
  have hu : quadraticASGenericU (K := K) n ∈ S := by
    simpa only [quadraticASInfinityZ, inv_inv] using S.inv_mem hz
  have hw : quadraticASInfinityW (K := K) n ∈ S :=
    ⟨algebraMap _ (FractionRing (QuadraticInfinityAlgebra K n)) (quadraticInfinityW n),
      (quadraticInfinityFractionMap_base n _).trans (quadraticInfinityGenericMap_W n)⟩
  have hv : quadraticASGenericV (K := K) n ∈ S := by
    have hp : quadraticASGenericU (K := K) n ^ (h n + 1) ∈ S := pow_mem hu _
    have hh := S.mul_mem hw hp
    simpa only [quadraticASInfinityW, quadraticASInfinityZ, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (quadraticASGenericU_ne_zero n), one_pow, mul_one] using hh
  have hp (p : K[X]) : algebraMap (RatFunc K) (QuadraticASGeneric K n)
      (algebraMap K[X] (RatFunc K) p) ∈ S := by
    rw [← quadraticASGenericU_aeval]
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hu))
      (p.aeval_mem_adjoin_singleton K (quadraticASGenericU n))
  have hr (r : RatFunc K) : algebraMap (RatFunc K) (QuadraticASGeneric K n) r ∈ S := by
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact S.div_mem (hp _) (hp _)
  intro x
  obtain ⟨a, b, rfl⟩ := quadraticAdjoinRoot_exists _ (asPolynomial_monic _)
    (asPolynomial_natDegree _) x
  exact S.add_mem (S.mul_mem (hr a) hv) (hr b)

noncomputable def quadraticInfinityFractionEquiv (n : ℕ) :
    FractionRing (QuadraticInfinityAlgebra K n) ≃ₐ[K] QuadraticASGeneric K n :=
  AlgEquiv.ofBijective (quadraticInfinityFractionMap n)
    ⟨(quadraticInfinityFractionMap n).injective, quadraticInfinityFractionMap_surjective n⟩

theorem quadraticInfinityFractionEquiv_Z (n : ℕ) :
    quadraticInfinityFractionEquiv (K := K) n
      (algebraMap (QuadraticInfinityAlgebra K n) (FractionRing (QuadraticInfinityAlgebra K n))
        (quadraticInfinityZ (K := K) n)) =
      quadraticASInfinityZ n :=
  (quadraticInfinityFractionMap_base n _).trans (quadraticInfinityGenericMap_Z (K := K) n)

theorem quadraticInfinityFractionEquiv_W (n : ℕ) :
    quadraticInfinityFractionEquiv (K := K) n
      (algebraMap (QuadraticInfinityAlgebra K n) (FractionRing (QuadraticInfinityAlgebra K n))
        (quadraticInfinityW (K := K) n)) =
      quadraticASInfinityW n :=
  (quadraticInfinityFractionMap_base n _).trans (quadraticInfinityGenericMap_W (K := K) n)

instance quadraticInfinityLocalFraction_scalarTower (n : ℕ) :
    IsScalarTower K (QuadraticInfinityLocalRing K n) (FractionRing (QuadraticInfinityAlgebra K n)) :=
  IsScalarTower.to₁₃₄ K (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n)
    (FractionRing (QuadraticInfinityAlgebra K n))

noncomputable def quadraticInfinityLocalFractionEquiv (n : ℕ) :
    FractionRing (QuadraticInfinityLocalRing K n) ≃ₐ[K] QuadraticASGeneric K n :=
  ((IsLocalization.algEquiv (nonZeroDivisors (QuadraticInfinityLocalRing K n))
    (FractionRing (QuadraticInfinityLocalRing K n))
    (FractionRing (QuadraticInfinityAlgebra K n))).restrictScalars K).trans (quadraticInfinityFractionEquiv n)

theorem quadraticInfinityLocalFractionEquiv_base (n : ℕ) (x : QuadraticInfinityAlgebra K n) :
    quadraticInfinityLocalFractionEquiv n
      (algebraMap (QuadraticInfinityLocalRing K n) (FractionRing (QuadraticInfinityLocalRing K n))
        (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n) x)) =
      quadraticInfinityGenericMap n x := by
  change quadraticInfinityFractionEquiv n
    ((IsLocalization.algEquiv (nonZeroDivisors (QuadraticInfinityLocalRing K n))
      (FractionRing (QuadraticInfinityLocalRing K n)) (FractionRing (QuadraticInfinityAlgebra K n)))
        (algebraMap (QuadraticInfinityLocalRing K n) (FractionRing (QuadraticInfinityLocalRing K n))
          (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityLocalRing K n) x))) = _
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  exact quadraticInfinityFractionMap_base n x

theorem quadraticInfinityLocalFractionEquiv_Z (n : ℕ) :
    quadraticInfinityLocalFractionEquiv (K := K) n
      (algebraMap (QuadraticInfinityLocalRing K n) (FractionRing (QuadraticInfinityLocalRing K n))
        (quadraticInfinityLocalZ n)) = quadraticASInfinityZ n :=
  (quadraticInfinityLocalFractionEquiv_base n (quadraticInfinityZ n)).trans
    (quadraticInfinityGenericMap_Z (K := K) n)

theorem quadraticInfinityLocalFractionEquiv_W (n : ℕ) :
    quadraticInfinityLocalFractionEquiv (K := K) n
      (algebraMap (QuadraticInfinityLocalRing K n) (FractionRing (QuadraticInfinityLocalRing K n))
        (quadraticInfinityLocalW n)) = quadraticASInfinityW n :=
  (quadraticInfinityLocalFractionEquiv_base n (quadraticInfinityW n)).trans
    (quadraticInfinityGenericMap_W (K := K) n)

end Suzuki
