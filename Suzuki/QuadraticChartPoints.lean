/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticOverlapChartMaps

/-! Points of either affine chart in an arbitrary coefficient algebra,
specified by the two coordinates and their defining equation. -/

namespace Suzuki

open Polynomial

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

noncomputable def quadraticASPoint (n : ℕ) (u v : R)
    (hv : v ^ 2 + v = u ^ (h n + 1) + u ^ (2 * h n + 1)) :
    ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] R :=
  AdjoinRoot.liftAlgHom (asPolynomial (quadraticASPolynomial n)) (aeval u) v (by
    rw [asPolynomial_eval₂]
    change _ + _ - aeval u (X ^ (h n + 1) + X ^ (2 * h n + 1)) = 0
    rw [map_add, map_pow, map_pow, aeval_X]
    exact sub_eq_zero.mpr hv)

theorem quadraticASPoint_U (n : ℕ) (u v : R) (hv) :
    quadraticASPoint (K := K) n u v hv (quadraticASU n) = u := by
  rw [quadraticASPoint, quadraticASU, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of, aeval_X]

theorem quadraticASPoint_V (n : ℕ) (u v : R) (hv) :
    quadraticASPoint (K := K) n u v hv (quadraticASV n) = v :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem quadraticASPoint_eta (n : ℕ) (f : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] R)
    (hv : f (quadraticASV n) ^ 2 + f (quadraticASV n) =
      f (quadraticASU n) ^ (h n + 1) + f (quadraticASU n) ^ (2 * h n + 1)) :
    quadraticASPoint n (f (quadraticASU n)) (f (quadraticASV n)) hv = f := by
  apply quadraticAS_algHom_ext
  · exact quadraticASPoint_U _ _ _ _
  · exact quadraticASPoint_V _ _ _ _

noncomputable def quadraticInfinityPoint (n : ℕ) (z w : R)
    (hw : w ^ 2 + w * z ^ (h n + 1) = z + z ^ (h n + 1)) :
    QuadraticInfinityAlgebra K n →ₐ[K] R :=
  AdjoinRoot.liftAlgHom (quadraticInfinityPolynomial n) (aeval z) w (by
    change eval₂ (aeval z).toRingHom w
      (X ^ 2 + C (X ^ (h n + 1)) * X - C (X + X ^ (h n + 1))) = 0
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    change _ + aeval z (X ^ (h n + 1)) * _ - aeval z (X + X ^ (h n + 1)) = 0
    simp only [map_add, map_pow, aeval_X]
    exact sub_eq_zero.mpr (by simpa only [mul_comm] using hw))

theorem quadraticInfinityPoint_Z (n : ℕ) (z w : R) (hw) :
    quadraticInfinityPoint (K := K) n z w hw (quadraticInfinityZ n) = z := by
  rw [quadraticInfinityPoint, quadraticInfinityZ, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of, aeval_X]

theorem quadraticInfinityPoint_W (n : ℕ) (z w : R) (hw) :
    quadraticInfinityPoint (K := K) n z w hw (quadraticInfinityW n) = w :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem quadraticInfinityPoint_eta (n : ℕ) (f : QuadraticInfinityAlgebra K n →ₐ[K] R)
    (hw : f (quadraticInfinityW n) ^ 2 + f (quadraticInfinityW n) * f (quadraticInfinityZ n) ^ (h n + 1) =
      f (quadraticInfinityZ n) + f (quadraticInfinityZ n) ^ (h n + 1)) :
    quadraticInfinityPoint n (f (quadraticInfinityZ n)) (f (quadraticInfinityW n)) hw = f := by
  apply quadraticInfinity_algHom_ext
  · exact quadraticInfinityPoint_Z _ _ _ _
  · exact quadraticInfinityPoint_W _ _ _ _

end Suzuki
