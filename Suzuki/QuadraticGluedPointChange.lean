/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticGluedChartPoints

/-! The affine chart point with an invertible `u` and the infinity chart
point with coordinates `z = u⁻¹`, `w = v * u⁻¹ ^ (h n + 1)` are the same
point of the glued residue curve. This is the coordinate change on the
principal overlap, read on points of an arbitrary coefficient algebra.
-/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]

theorem quadraticAS_generator_equation (n : ℕ) :
    quadraticASV (K := K) n ^ 2 + quadraticASV n =
      quadraticASU n ^ (h n + 1) + quadraticASU n ^ (2 * h n + 1) := by
  have hh := asGenerator_equation (quadraticASPolynomial (K := K) n)
  rw [quadraticASU, quadraticASV, hh, quadraticASPolynomial, map_add, map_pow, map_pow]

theorem quadraticASPoint_equation (n : ℕ)
    (φ : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] R) :
    φ (quadraticASV n) ^ 2 + φ (quadraticASV n) =
      φ (quadraticASU n) ^ (h n + 1) + φ (quadraticASU n) ^ (2 * h n + 1) := by
  have := congrArg φ (quadraticAS_generator_equation (K := K) n)
  simpa only [map_add, map_pow] using this

theorem quadraticInfinityPoint_equation (n : ℕ) (ψ : QuadraticInfinityAlgebra K n →ₐ[K] R) :
    ψ (quadraticInfinityW n) ^ 2 +
        ψ (quadraticInfinityW n) * ψ (quadraticInfinityZ n) ^ (h n + 1) =
      ψ (quadraticInfinityZ n) + ψ (quadraticInfinityZ n) ^ (h n + 1) := by
  have := congrArg ψ (quadraticInfinity_equation (K := K) n)
  simpa only [map_add, map_mul, map_pow] using this

/-- The two chart points agree whenever the affine coordinate `u` is invertible
and the infinity coordinates are the expected ones. -/
theorem quadraticGluedPoint_change (n : ℕ)
    (φ : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] R)
    (ψ : QuadraticInfinityAlgebra K n →ₐ[K] R) (t : R)
    (ht : φ (quadraticASU n) * t = 1)
    (hZ : ψ (quadraticInfinityZ n) = t)
    (hW : ψ (quadraticInfinityW n) = φ (quadraticASV n) * t ^ (h n + 1)) :
    quadraticGluedASPoint (K := K) n φ = quadraticGluedInfinityChartPoint n ψ := by
  have hunit : IsUnit (φ (quadraticASU (K := K) n)) := IsUnit.of_mul_eq_one _ ht
  let F : QuadraticAffineOverlap K n →ₐ[K] R :=
    IsLocalization.Away.liftAlgHom (quadraticASU (K := K) n) hunit
  have hbase : ∀ x : ASAlgebra (quadraticASPolynomial (K := K) n),
      F (algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n))
        (QuadraticAffineOverlap K n) x) = φ x := by
    intro x
    exact IsLocalization.Away.lift_eq (quadraticASU (K := K) n) hunit x
  have hinv : F (quadraticAffineOverlapUInv (K := K) n) = t := by
    refine map_away_invSelf_of_mul_eq_one (quadraticASU (K := K) n)
      (S := QuadraticAffineOverlap K n) F.toRingHom t ?_
    change F (algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n))
      (QuadraticAffineOverlap K n) (quadraticASU n)) * t = 1
    rw [hbase]
    exact ht
  have h1 : F.comp (IsScalarTower.toAlgHom K
      (ASAlgebra (quadraticASPolynomial (K := K) n)) (QuadraticAffineOverlap K n)) = φ :=
    AlgHom.ext hbase
  have h2 : F.comp (quadraticInfinityToAffineOverlap n) = ψ := by
    refine quadraticInfinity_algHom_ext n ?_ ?_
    · rw [AlgHom.comp_apply, quadraticInfinityToAffineOverlap_Z, hinv, hZ]
    · rw [AlgHom.comp_apply, quadraticInfinityToAffineOverlap_W, map_mul, map_pow, hinv, hW]
      congr 1
      exact hbase _
  have hover := quadraticGluedChartPoint_overlap (K := K) (R := R) n F
  rw [h1, h2] at hover
  exact hover

end Suzuki
