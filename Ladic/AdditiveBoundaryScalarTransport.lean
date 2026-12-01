/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.LinearMap.Basic

/-! Scalar compatibility of an additive connecting map is transported
through its additive comparison equivalences. -/

noncomputable section
namespace Ladic
variable {L : Type*} [Ring L]
  {A B A' B' : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup A'] [AddCommGroup B'] [Module L A] [Module L B]

theorem additiveBoundaryScalarTransport (eA : A ≃+ A') (eB : B ≃+ B')
    (δ : A' →+ B') (a : L) (sA : A' → A') (sB : B' → B')
    (hA : ∀ x, eA (a • x) = sA (eA x))
    (hB : ∀ y, eB (a • y) = sB (eB y))
    (hδ : ∀ z, δ (sA z) = sB (δ z)) (x : A) :
    (eB.symm.toAddMonoidHom.comp (δ.comp eA.toAddMonoidHom)) (a • x) =
      a • (eB.symm.toAddMonoidHom.comp (δ.comp eA.toAddMonoidHom)) x := by
  apply eB.injective
  change eB (eB.symm (δ (eA (a • x)))) = eB (a • eB.symm (δ (eA x)))
  rw [AddEquiv.apply_symm_apply, hA, hδ, hB, AddEquiv.apply_symm_apply]

def additiveHomLinearOfSmul (f : A →+ B)
    (h : ∀ (a : L) (x : A), f (a • x) = a • f x) : A →ₗ[L] B :=
  { f with map_smul' := h }

end Ladic
