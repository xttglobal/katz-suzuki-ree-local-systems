/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ASAlgebra
import Mathlib.RingTheory.AlgebraTower

/-! The first equation `u²+u=a*x`, with `a≠0`, identifies its affine
algebra with a polynomial ring in `u`. The isomorphism records the
original coordinate `x=a⁻¹(u²+u)`.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

noncomputable def asLinearForward (a : K) (ha : a ≠ 0) :
    ASAlgebra (C a * X) →ₐ[K] K[X] :=
  AdjoinRoot.liftAlgHom (asPolynomial (C a * X))
    (aeval (C a⁻¹ * (X ^ 2 + X))) X (by
      rw [asPolynomial_eval₂]
      change X ^ 2 + X - aeval (C a⁻¹ * (X ^ 2 + X)) (C a * X) = 0
      rw [map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_self])

theorem asLinearForward_generator (a : K) (ha : a ≠ 0) :
    asLinearForward a ha (asGenerator (C a * X)) = X :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem asLinearForward_base (a : K) (ha : a ≠ 0) (p : K[X]) :
    asLinearForward a ha (algebraMap K[X] (ASAlgebra (C a * X)) p) =
      aeval (C a⁻¹ * (X ^ 2 + X)) p :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

noncomputable def asLinearBackward (a : K) : K[X] →ₐ[K] ASAlgebra (C a * X) :=
  aeval (asGenerator (C a * X))

theorem asLinearBackward_X (a : K) :
    asLinearBackward a X = asGenerator (C a * X) := aeval_X _

theorem asLinearBackward_baseImage (a : K) (ha : a ≠ 0) :
    asLinearBackward a (C a⁻¹ * (X ^ 2 + X)) =
      algebraMap K[X] (ASAlgebra (C a * X)) X := by
  rw [map_mul, map_add, map_pow, asLinearBackward_X]
  rw [show asLinearBackward a (C a⁻¹) = algebraMap K (ASAlgebra (C a * X)) a⁻¹ from aeval_C _ _]
  rw [asGenerator_equation, map_mul]
  change algebraMap K (ASAlgebra (C a * X)) a⁻¹ *
    (algebraMap K (ASAlgebra (C a * X)) a * _) = _
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

noncomputable def asLinearEquiv (a : K) (ha : a ≠ 0) :
    ASAlgebra (C a * X) ≃ₐ[K] K[X] := by
  refine AlgEquiv.ofAlgHom (asLinearForward a ha) (asLinearBackward a) ?_ ?_
  · apply Polynomial.algHom_ext
    change asLinearForward a ha (asLinearBackward a X) = X
    rw [asLinearBackward_X, asLinearForward_generator]
  · apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      change asLinearBackward a
        (asLinearForward a ha (algebraMap K[X] (ASAlgebra (C a * X)) X)) = _
      rw [asLinearForward_base, aeval_X, asLinearBackward_baseImage a ha]
      rfl
    · change asLinearBackward a (asLinearForward a ha (asGenerator (C a * X))) = _
      rw [asLinearForward_generator, asLinearBackward_X]
      rfl

theorem asLinearEquiv_generator (a : K) (ha : a ≠ 0) :
    asLinearEquiv a ha (asGenerator (C a * X)) = X := asLinearForward_generator a ha

theorem asLinearEquiv_base (a : K) (ha : a ≠ 0) (p : K[X]) :
    asLinearEquiv a ha (algebraMap K[X] (ASAlgebra (C a * X)) p) =
      aeval (C a⁻¹ * (X ^ 2 + X)) p := asLinearForward_base a ha p

theorem asLinearEquiv_base_X (a : K) (ha : a ≠ 0) :
    asLinearEquiv a ha (algebraMap K[X] (ASAlgebra (C a * X)) X) =
      C a⁻¹ * (X ^ 2 + X) :=
  (asLinearForward_base a ha X).trans (aeval_X _)

end Suzuki
