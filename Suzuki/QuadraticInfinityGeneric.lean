/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityChart
import Suzuki.QuadraticAdjoinRoot

/-! The infinity chart maps to the explicit quadratic generic field via
`z=1/u` and `w=v*z^(h+1)`.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

attribute [local instance] quadraticASGenericField

noncomputable def quadraticInfinityGenericMap (n : ℕ) :
    QuadraticInfinityAlgebra K n →ₐ[K] QuadraticASGeneric K n :=
  AdjoinRoot.liftAlgHom (quadraticInfinityPolynomial n)
    (aeval (quadraticASInfinityZ n)) (quadraticASInfinityW n) (by
      change eval₂ (aeval (quadraticASInfinityZ n)).toRingHom (quadraticASInfinityW n)
        (X ^ 2 + C (X ^ (h n + 1)) * X - C (X + X ^ (h n + 1))) = 0
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
      change quadraticASInfinityW (K := K) n ^ 2 +
        aeval (quadraticASInfinityZ n) (X ^ (h n + 1)) * quadraticASInfinityW n -
        aeval (quadraticASInfinityZ n) (X + X ^ (h n + 1)) = 0
      simp only [map_add, map_pow, aeval_X]
      exact sub_eq_zero.mpr (by simpa only [mul_comm] using quadraticASInfinity_equation n))

theorem quadraticInfinityGenericMap_Z (n : ℕ) :
    quadraticInfinityGenericMap (K := K) n (quadraticInfinityZ n) = quadraticASInfinityZ n := by
  rw [quadraticInfinityGenericMap, quadraticInfinityZ, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.liftAlgHom_of, aeval_X]

theorem quadraticInfinityGenericMap_W (n : ℕ) :
    quadraticInfinityGenericMap (K := K) n (quadraticInfinityW n) = quadraticASInfinityW n :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem ratFunc_inverse_X_transcendental : Transcendental K ((RatFunc.X : RatFunc K)⁻¹) := by
  rw [Transcendental, IsAlgebraic.inv_iff]
  exact RatFunc.transcendental_X

theorem quadraticASInfinityZ_aeval (n : ℕ) (p : K[X]) :
    aeval (quadraticASInfinityZ (K := K) n) p =
      algebraMap (RatFunc K) (QuadraticASGeneric K n) (aeval (RatFunc.X⁻¹) p) := by
  have hh : aeval (quadraticASInfinityZ (K := K) n) =
      (IsScalarTower.toAlgHom K (RatFunc K) (QuadraticASGeneric K n)).comp
        (aeval (RatFunc.X⁻¹)) := by
    apply Polynomial.algHom_ext
    simp only [aeval_X, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
      quadraticASInfinityZ, quadraticASGenericU, map_inv₀]
  exact congrArg (fun f : K[X] →ₐ[K] QuadraticASGeneric K n => f p) hh

theorem quadraticInfinityGenericMap_base (n : ℕ) (p : K[X]) :
    quadraticInfinityGenericMap (K := K) n (algebraMap K[X] (QuadraticInfinityAlgebra K n) p) =
      algebraMap (RatFunc K) (QuadraticASGeneric K n) (aeval (RatFunc.X⁻¹) p) := by
  rw [quadraticInfinityGenericMap, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
  exact quadraticASInfinityZ_aeval n p

theorem quadraticInfinityGenericMap_injective (n : ℕ) :
    Function.Injective (quadraticInfinityGenericMap (K := K) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, b, rfl⟩ := quadraticAdjoinRoot_exists (quadraticInfinityPolynomial n)
    (quadraticInfinityPolynomial_monic n) (quadraticInfinityPolynomial_natDegree n) x
  rw [map_add, map_mul, quadraticInfinityGenericMap_base, quadraticInfinityGenericMap_base] at hx
  change algebraMap (RatFunc K) (QuadraticASGeneric K n) (aeval (RatFunc.X⁻¹) a) *
    quadraticInfinityGenericMap n (quadraticInfinityW n) +
    algebraMap (RatFunc K) (QuadraticASGeneric K n) (aeval (RatFunc.X⁻¹) b) = 0 at hx
  rw [quadraticInfinityGenericMap_W, quadraticASInfinityW, quadraticASInfinityZ,
    quadraticASGenericU, ← map_inv₀] at hx
  have hh : algebraMap (RatFunc K) (QuadraticASGeneric K n)
      (aeval (RatFunc.X⁻¹) a * (RatFunc.X⁻¹) ^ (h n + 1)) * quadraticASGenericV n +
      algebraMap (RatFunc K) (QuadraticASGeneric K n) (aeval (RatFunc.X⁻¹) b) = 0 := by
    simpa only [map_mul, map_pow, mul_assoc, mul_left_comm, mul_comm] using hx
  obtain ⟨ha, hb⟩ := quadraticAdjoinRoot_linear_eq_zero _
    (asPolynomial_monic _) (asPolynomial_natDegree _) _ _ hh
  have ha' : aeval (RatFunc.X⁻¹) a = 0 :=
    (mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
  have hai : Function.Injective (aeval (RatFunc.X⁻¹) : K[X] →ₐ[K] RatFunc K) :=
    transcendental_iff_injective.mp ratFunc_inverse_X_transcendental
  have ha0 : a = 0 := hai (ha'.trans (map_zero _).symm)
  have hb0 : b = 0 := hai (hb.trans (map_zero _).symm)
  simp only [ha0, hb0, map_zero, zero_mul, add_zero]

theorem quadraticInfinityAlgebra_isDomain (n : ℕ) : IsDomain (QuadraticInfinityAlgebra K n) :=
  Function.Injective.isDomain (quadraticInfinityGenericMap n).toRingHom
    (quadraticInfinityGenericMap_injective n)

end Suzuki
