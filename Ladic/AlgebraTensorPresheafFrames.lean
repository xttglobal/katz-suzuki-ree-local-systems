/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleTensor
public import Ladic.ScalarExtensionLineNaturality
public import Ladic.ModuleFrameAlgebra

/-! A free-line coordinate at one object supplies a frame on every
refinement of that object in the tensor presheaf. -/

@[expose] public noncomputable section
universe u v w t
namespace Ladic
open CategoryTheory Opposite TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type w} [Category.{t} C] {R : Type u} [CommRing R]
  (A : Cᵒᵖ ⥤ CommAlgCat.{v} R)
  (M : Type u) [AddCommGroup M] [Module R M]

/-- A chosen line basis remains a basis after every coefficient
restriction. No flatness or local-section hypothesis on the restriction is
needed: it is scalar extension of an already trivial line. -/
theorem algebraTensorPresheaf_frame_restrict {U V : Cᵒᵖ}
    (e : A.obj U ⊗[R] M ≃ₗ[A.obj U] A.obj U) (f : U ⟶ V) :
    IsModuleFrame (R := A.obj V)
      ((algebraTensorPresheaf A M).map f (e.symm 1)) := by
  letI : Algebra (A.obj U) (A.obj V) := (A.map f).hom.toRingHom.toAlgebra
  letI : IsScalarTower R (A.obj U) (A.obj V) :=
    IsScalarTower.of_algHom (A.map f).hom
  let k : A.obj V ⊗[R] M ≃ₗ[A.obj V] A.obj V :=
    scalarExtensionLineTrivialization R (A.obj U) (A.obj V) M e
  let x : A.obj V ⊗[R] M := (algebraTensorPresheaf A M).map f (e.symm 1)
  have hx : k x = 1 := by
    have h := scalarExtensionLineTrivialization_baseChange
      R (A.obj U) (A.obj V) M e (e.symm 1)
    change k x = (A.map f).hom (e (e.symm 1)) at h
    exact h.trans (by rw [e.apply_symm_apply, map_one])
  have hscale : (fun a : A.obj V => a • x) = k.symm := by
    funext a
    apply k.injective
    rw [k.map_smul, hx, smul_eq_mul, mul_one, k.apply_symm_apply]
  change Function.Bijective (fun a : A.obj V => a • x)
  rw [hscale]
  exact k.symm.bijective

end Ladic
