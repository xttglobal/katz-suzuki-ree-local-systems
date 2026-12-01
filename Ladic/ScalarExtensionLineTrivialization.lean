/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! A scalar-extension trivialization stays a trivialization after any
further coefficient map. Its formula retains the original coordinates. -/

@[expose] public noncomputable section
open TensorProduct
namespace Ladic

variable (R S B M : Type*) [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  [AddCommGroup M] [Module R M]

/-- Extend the given free-line trivialization through an arbitrary algebra,
using the tensor associativity and unit equivalences. -/
def scalarExtensionLineTrivialization (e : S ⊗[R] M ≃ₗ[S] S) :
    B ⊗[R] M ≃ₗ[B] B :=
  (AlgebraTensorModule.cancelBaseChange R S B B M).symm.trans
    ((AlgebraTensorModule.congr (LinearEquiv.refl B B) e).trans
      (AlgebraTensorModule.rid S B B))

@[simp] theorem scalarExtensionLineTrivialization_tmul
    (e : S ⊗[R] M ≃ₗ[S] S) (b : B) (m : M) :
    scalarExtensionLineTrivialization R S B M e (b ⊗ₜ[R] m) =
      b * algebraMap S B (e ((1 : S) ⊗ₜ[R] m)) := by
  change e ((1 : S) ⊗ₜ[R] m) • b = _
  rw [Algebra.smul_def, mul_comm]

/-- Agreement on the original local coordinates proves that a candidate
linear map is this trivialization, and hence is bijective. -/
theorem scalarExtensionLineMap_bijective
    (e : S ⊗[R] M ≃ₗ[S] S) (f : B ⊗[R] M →ₗ[B] B)
    (h : ∀ m, f ((1 : B) ⊗ₜ[R] m) =
      algebraMap S B (e ((1 : S) ⊗ₜ[R] m))) : Function.Bijective f := by
  have hf : f = (scalarExtensionLineTrivialization R S B M e).toLinearMap := by
    apply AlgebraTensorModule.ext
    intro b m
    have ht : b ⊗ₜ[R] m = b • ((1 : B) ⊗ₜ[R] m) := by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (congrArg f ht).trans ((f.map_smul b _).trans
      ((congrArg (fun z : B => b • z) (h m)).trans
        (scalarExtensionLineTrivialization_tmul R S B M e b m).symm))
  exact hf ▸ (scalarExtensionLineTrivialization R S B M e).bijective

end Ladic
