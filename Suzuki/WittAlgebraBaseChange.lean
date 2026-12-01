/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebraLift
import Mathlib.RingTheory.TensorProduct.Basic

/-! The presented AS-Witt algebra commutes with arbitrary extension of
nontrivial characteristic-two base rings. The comparison is an isomorphism
from the tensor product, constructed on the universal Witt solution.
-/

namespace Suzuki

open scoped TensorProduct

variable {A B : Type*} [CommRing A] [Nontrivial A] [CharP A 2]
  [CommRing B] [Nontrivial B] [CharP B 2] [Algebra A B]

noncomputable def wittBaseChangeHom (f : W₂ A) :
    WittAlgebra f →ₐ[A] WittAlgebra (W₂.map (algebraMap A B) f) :=
  wittLift f (wittUniversal (W₂.map (algebraMap A B) f)) (by
    rw [wittUniversal_equation, W₂.map_comp, ← IsScalarTower.algebraMap_eq])

omit [Nontrivial A] [CharP A 2] in
theorem wittBaseChangeHom_universal (f : W₂ A) :
    W₂.map (wittBaseChangeHom (B := B) f).toRingHom (wittUniversal f) =
      wittUniversal (W₂.map (algebraMap A B) f) := wittLift_universal _ _ _

noncomputable def wittTensorForward (f : W₂ A) :
    B ⊗[A] WittAlgebra f →ₐ[B] WittAlgebra (W₂.map (algebraMap A B) f) :=
  AlgHom.liftEquiv A B _ _ (wittBaseChangeHom f)

omit [Nontrivial A] [CharP A 2] in
theorem wittTensorForward_includeRight (f : W₂ A) :
    ((wittTensorForward (B := B) f).restrictScalars A).comp
      Algebra.TensorProduct.includeRight = wittBaseChangeHom f :=
  (AlgHom.liftEquiv A B _ _).left_inv _

instance wittTensor_nontrivial (f : W₂ A) : Nontrivial (B ⊗[A] WittAlgebra f) :=
  (wittTensorForward (B := B) f).toRingHom.domain_nontrivial

omit [Nontrivial A] [CharP A 2] in
theorem wittTensor_base_injective (f : W₂ A) :
    Function.Injective (algebraMap B (B ⊗[A] WittAlgebra f)) := by
  intro x y h
  apply wittAlgebra_base_injective (W₂.map (algebraMap A B) f)
  simpa only [AlgHom.commutes] using congrArg (wittTensorForward (B := B) f) h

instance wittTensor_charP (f : W₂ A) : CharP (B ⊗[A] WittAlgebra f) 2 :=
  charP_of_injective_algebraMap (wittTensor_base_injective f) 2

noncomputable def wittTensorBackward (f : W₂ A) :
    WittAlgebra (W₂.map (algebraMap A B) f) →ₐ[B] B ⊗[A] WittAlgebra f :=
  wittLift (W₂.map (algebraMap A B) f)
    (W₂.map (Algebra.TensorProduct.includeRight : WittAlgebra f →ₐ[A] B ⊗[A] WittAlgebra f).toRingHom
      (wittUniversal f)) (by
    rw [← W₂.map_artinSchreier, wittUniversal_equation, W₂.map_algebraMap,
      W₂.map_comp, ← IsScalarTower.algebraMap_eq])

theorem wittTensorBackward_universal (f : W₂ A) :
    W₂.map (wittTensorBackward (B := B) f).toRingHom
        (wittUniversal (W₂.map (algebraMap A B) f)) =
      W₂.map (Algebra.TensorProduct.includeRight : WittAlgebra f →ₐ[A] B ⊗[A] WittAlgebra f).toRingHom
        (wittUniversal f) := wittLift_universal _ _ _

omit [Nontrivial A] [CharP A 2] in
theorem wittTensorForward_universal (f : W₂ A) :
    W₂.map (wittTensorForward (B := B) f).toRingHom
      (W₂.map (Algebra.TensorProduct.includeRight : WittAlgebra f →ₐ[A] B ⊗[A] WittAlgebra f).toRingHom
        (wittUniversal f)) = wittUniversal (W₂.map (algebraMap A B) f) := by
  rw [W₂.map_comp]
  change W₂.map (((wittTensorForward (B := B) f).restrictScalars A).comp
    Algebra.TensorProduct.includeRight).toRingHom _ = _
  rw [wittTensorForward_includeRight, wittBaseChangeHom_universal]

noncomputable def wittBaseChangeEquiv (f : W₂ A) :
    B ⊗[A] WittAlgebra f ≃ₐ[B] WittAlgebra (W₂.map (algebraMap A B) f) := by
  refine AlgEquiv.ofAlgHom (wittTensorForward f) (wittTensorBackward f) ?_ ?_
  · apply wittAlgebra_hom_ext_universal (W₂.map (algebraMap A B) f)
    change W₂.map ((wittTensorForward f).toRingHom.comp (wittTensorBackward f).toRingHom) _ =
      W₂.map (RingHom.id _) _
    rw [← W₂.map_comp, W₂.map_id, wittTensorBackward_universal, wittTensorForward_universal]
  · apply Algebra.TensorProduct.ext_ring
    apply wittAlgebra_hom_ext_universal f
    change W₂.map ((wittTensorBackward f).toRingHom.comp
      ((wittTensorForward f).toRingHom.comp
        (Algebra.TensorProduct.includeRight : WittAlgebra f →ₐ[A] B ⊗[A] WittAlgebra f).toRingHom))
        (wittUniversal f) = W₂.map
      (Algebra.TensorProduct.includeRight : WittAlgebra f →ₐ[A] B ⊗[A] WittAlgebra f).toRingHom
        (wittUniversal f)
    rw [← W₂.map_comp, ← W₂.map_comp, wittTensorForward_universal, wittTensorBackward_universal]

end Suzuki
