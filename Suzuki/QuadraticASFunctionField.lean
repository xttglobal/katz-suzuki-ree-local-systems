/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASDeck
import Suzuki.QuadraticInfinityFunctionField

/-! The affine Artin–Schreier curve and the infinity chart have the same
explicit quadratic function field, with the affine coordinates checked.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

attribute [local instance] quadraticASGenericField

noncomputable def quadraticASAffineGenericMap (n : ℕ) :
    ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] QuadraticASGeneric K n :=
  AdjoinRoot.liftAlgHom (asPolynomial (quadraticASPolynomial n))
    ((IsScalarTower.toAlgHom K (RatFunc K) (QuadraticASGeneric K n)).comp
      (IsScalarTower.toAlgHom K K[X] (RatFunc K))) (quadraticASGenericV n) (by
    rw [asPolynomial_eval₂]
    exact sub_eq_zero.mpr (asGenerator_equation _))

theorem quadraticASAffineGenericMap_base (n : ℕ) (p : K[X]) :
    quadraticASAffineGenericMap n
      (algebraMap K[X] (ASAlgebra (quadraticASPolynomial n)) p) =
      algebraMap (RatFunc K) (QuadraticASGeneric K n) (algebraMap K[X] (RatFunc K) p) := by
  rw [quadraticASAffineGenericMap, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
  rfl

theorem quadraticASAffineGenericMap_U (n : ℕ) :
    quadraticASAffineGenericMap (K := K) n (quadraticASU n) = quadraticASGenericU n :=
  quadraticASAffineGenericMap_base n X

theorem quadraticASAffineGenericMap_V (n : ℕ) :
    quadraticASAffineGenericMap (K := K) n (quadraticASV n) = quadraticASGenericV n :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem quadraticASAffineGenericMap_injective (n : ℕ) :
    Function.Injective (quadraticASAffineGenericMap (K := K) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, b, rfl⟩ := quadraticAdjoinRoot_exists _ (asPolynomial_monic _)
    (asPolynomial_natDegree _) x
  rw [map_add, map_mul, quadraticASAffineGenericMap_base, quadraticASAffineGenericMap_base] at hx
  change algebraMap (RatFunc K) (QuadraticASGeneric K n) (algebraMap K[X] (RatFunc K) a) *
    quadraticASAffineGenericMap n (quadraticASV n) +
    algebraMap (RatFunc K) (QuadraticASGeneric K n) (algebraMap K[X] (RatFunc K) b) = 0 at hx
  rw [quadraticASAffineGenericMap_V] at hx
  obtain ⟨ha, hb⟩ := quadraticAdjoinRoot_linear_eq_zero _ (asPolynomial_monic _)
    (asPolynomial_natDegree _) _ _ hx
  have ha0 : a = 0 := RatFunc.algebraMap_injective K (ha.trans (map_zero _).symm)
  have hb0 : b = 0 := RatFunc.algebraMap_injective K (hb.trans (map_zero _).symm)
  simp only [ha0, hb0, map_zero, zero_mul, add_zero]

theorem quadraticASAffine_isDomain (n : ℕ) :
    IsDomain (ASAlgebra (quadraticASPolynomial (K := K) n)) :=
  Function.Injective.isDomain (quadraticASAffineGenericMap n).toRingHom
    (quadraticASAffineGenericMap_injective n)

attribute [local instance] quadraticASAffine_isDomain

noncomputable def quadraticASAffineFractionMap (n : ℕ) :
    FractionRing (ASAlgebra (quadraticASPolynomial (K := K) n)) →ₐ[K] QuadraticASGeneric K n :=
  IsFractionRing.liftAlgHom (quadraticASAffineGenericMap_injective n)

theorem quadraticASAffineFractionMap_base (n : ℕ) (x : ASAlgebra (quadraticASPolynomial (K := K) n)) :
    quadraticASAffineFractionMap n (algebraMap _ (FractionRing (ASAlgebra (quadraticASPolynomial n))) x) =
      quadraticASAffineGenericMap n x :=
  IsFractionRing.lift_algebraMap (quadraticASAffineGenericMap_injective n) x

theorem quadraticASGeneric_mem_of_coordinates (n : ℕ) (S : IntermediateField K (QuadraticASGeneric K n))
    (hu : quadraticASGenericU n ∈ S) (hv : quadraticASGenericV n ∈ S) (x : QuadraticASGeneric K n) :
    x ∈ S := by
  have hp (p : K[X]) : algebraMap (RatFunc K) (QuadraticASGeneric K n)
      (algebraMap K[X] (RatFunc K) p) ∈ S := by
    rw [← quadraticASGenericU_aeval]
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hu))
      (p.aeval_mem_adjoin_singleton K (quadraticASGenericU n))
  have hr (r : RatFunc K) : algebraMap (RatFunc K) (QuadraticASGeneric K n) r ∈ S := by
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact S.div_mem (hp _) (hp _)
  obtain ⟨a, b, rfl⟩ := quadraticAdjoinRoot_exists _ (asPolynomial_monic _)
    (asPolynomial_natDegree _) x
  exact S.add_mem (S.mul_mem (hr a) hv) (hr b)

theorem quadraticASAffineFractionMap_surjective (n : ℕ) :
    Function.Surjective (quadraticASAffineFractionMap (K := K) n) := by
  apply quadraticASGeneric_mem_of_coordinates n (quadraticASAffineFractionMap n).fieldRange
  · exact ⟨algebraMap _ (FractionRing (ASAlgebra (quadraticASPolynomial (K := K) n))) (quadraticASU n),
      (quadraticASAffineFractionMap_base n _).trans (quadraticASAffineGenericMap_U n)⟩
  · exact ⟨algebraMap _ (FractionRing (ASAlgebra (quadraticASPolynomial (K := K) n))) (quadraticASV n),
      (quadraticASAffineFractionMap_base n _).trans (quadraticASAffineGenericMap_V n)⟩

noncomputable def quadraticASAffineFractionEquiv (n : ℕ) :
    FractionRing (ASAlgebra (quadraticASPolynomial (K := K) n)) ≃ₐ[K] QuadraticASGeneric K n :=
  AlgEquiv.ofBijective (quadraticASAffineFractionMap n)
    ⟨(quadraticASAffineFractionMap n).injective, quadraticASAffineFractionMap_surjective n⟩

theorem quadraticASAffineFractionEquiv_U (n : ℕ) :
    quadraticASAffineFractionEquiv (K := K) n
      (algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n)) _ (quadraticASU n)) =
      quadraticASGenericU n :=
  (quadraticASAffineFractionMap_base n _).trans (quadraticASAffineGenericMap_U (K := K) n)

theorem quadraticASAffineFractionEquiv_V (n : ℕ) :
    quadraticASAffineFractionEquiv (K := K) n
      (algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n)) _ (quadraticASV n)) =
      quadraticASGenericV n :=
  (quadraticASAffineFractionMap_base n _).trans (quadraticASAffineGenericMap_V (K := K) n)

end Suzuki
