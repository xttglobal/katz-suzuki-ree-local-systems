/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
open scoped TensorProduct
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Flat tensor base change preserves the compatible-pair description
of a cartesian square of modules. -/
theorem flat_tensor_cartesian (R M N P Q : Type*)
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    [Module R M] [Module R N] [Module R P] [Module R Q] [Module.Flat R M]
    (u : R →ₗ[R] N) (v : R →ₗ[R] P) (f : N →ₗ[R] Q) (g : P →ₗ[R] Q)
    (hex : Function.Exact (u.prod v) (f.coprod (-g)))
    (x : M ⊗[R] N) (y : M ⊗[R] P) (hxy : f.lTensor M x = g.lTensor M y) :
    ∃ z : M ⊗[R] R, u.lTensor M z = x ∧ v.lTensor M z = y := by
  let E := TensorProduct.prodRight R R M N P
  have hd : (f.coprod (-g)).lTensor M =
      ((f.lTensor M).coprod (-(g.lTensor M))).comp E.toLinearMap := by
    apply TensorProduct.ext'
    intro m p
    change m ⊗ₜ[R] (f p.1 + -(g p.2)) =
      m ⊗ₜ[R] f p.1 + -(m ⊗ₜ[R] g p.2)
    rw [TensorProduct.tmul_add, TensorProduct.tmul_neg]
  have hi : E.toLinearMap.comp ((u.prod v).lTensor M) =
      (u.lTensor M).prod (v.lTensor M) := by
    apply TensorProduct.ext'
    intro m r
    rfl
  have hz : (f.coprod (-g)).lTensor M (E.symm (x, y)) = 0 := by
    rw [hd]
    simp [hxy]
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact M hex (E.symm (x, y))).mp hz
  have heq := congrArg E hz
  change E.toLinearMap (((u.prod v).lTensor M) z) = E (E.symm (x, y)) at heq
  rw [← LinearMap.comp_apply, hi, E.apply_symm_apply] at heq
  exact ⟨z, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- In the algebra case, a compatible tensor pair descends to an element
of the base-changed base ring itself. -/
theorem flat_tensor_cartesian_algebra (R B S T U : Type*)
    [CommRing R] [CommRing B] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R B] [Algebra R S] [Algebra R T] [Algebra R U] [Module.Flat R B]
    (f : S →ₐ[R] U) (g : T →ₐ[R] U)
    (hex : Function.Exact ((Algebra.linearMap R S).prod (Algebra.linearMap R T))
      (f.toLinearMap.coprod (-g.toLinearMap)))
    (x : B ⊗[R] S) (y : B ⊗[R] T)
    (hxy : f.toLinearMap.lTensor B x = g.toLinearMap.lTensor B y) :
    ∃ b : B, algebraMap B (B ⊗[R] S) b = x ∧ algebraMap B (B ⊗[R] T) b = y := by
  obtain ⟨z, hz, hw⟩ := flat_tensor_cartesian R B S T U
    (Algebra.linearMap R S) (Algebra.linearMap R T) f.toLinearMap g.toLinearMap hex x y hxy
  have hS : (Algebra.linearMap R S).lTensor B =
      (Algebra.linearMap B (B ⊗[R] S)).restrictScalars R ∘ₗ
        (TensorProduct.rid R B).toLinearMap := by
    apply TensorProduct.ext'
    intro b r
    change b ⊗ₜ[R] algebraMap R S r = (r • b) ⊗ₜ[R] (1 : S)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hT : (Algebra.linearMap R T).lTensor B =
      (Algebra.linearMap B (B ⊗[R] T)).restrictScalars R ∘ₗ
        (TensorProduct.rid R B).toLinearMap := by
    apply TensorProduct.ext'
    intro b r
    change b ⊗ₜ[R] algebraMap R T r = (r • b) ⊗ₜ[R] (1 : T)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  refine ⟨TensorProduct.rid R B z, ?_, ?_⟩
  · rw [hS] at hz
    exact hz
  · rw [hT] at hw
    exact hw

end Ladic
