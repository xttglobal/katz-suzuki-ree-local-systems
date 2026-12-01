/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleTensor
public import Ladic.ScalarExtensionLineTrivialization

/-! A tensor-presheaf map which gives a line trivialization at one object
remains bijective over that object. Its coordinates at the smaller object
are determined by restriction naturality. -/

@[expose] public noncomputable section
universe u v w t
namespace Ladic
open CategoryTheory Opposite TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type w} [Category.{t} C] {R : Type u} [CommRing R]
  (A : Cᵒᵖ ⥤ CommAlgCat.{v} R)
  (M : Type u) [AddCommGroup M] [Module R M]

/-- If a tensor-presheaf morphism agrees with a local free-line
trivialization, every restriction compatible with the two frame
evaluations is bijective. The further scalar action and scalar tower come
from the presheaf's specified algebra map, not from extra hypotheses. -/
theorem algebraTensorPresheaf_map_bijective_of_local_trivialization
    {F : PresheafOfModules.{max u v} (algebraCoefficientPresheaf A)}
    (φ : algebraTensorPresheaf A M ⟶ F)
    {U V : Cᵒᵖ} (h : U ⟶ V)
    (eU : F.obj U ≃ₗ[A.obj U] A.obj U)
    (eV : F.obj V ≃ₗ[A.obj V] A.obj V)
    (hEval : ∀ x : F.obj U, eV (F.map h x) = (A.map h).hom (eU x))
    (e : A.obj U ⊗[R] M ≃ₗ[A.obj U] A.obj U)
    (he : ∀ x : A.obj U ⊗[R] M, eU (φ.app U x) = e x) :
    Function.Bijective (φ.app V) := by
  letI : Algebra (A.obj U) (A.obj V) := (A.map h).hom.toRingHom.toAlgebra
  letI : IsScalarTower R (A.obj U) (A.obj V) :=
    IsScalarTower.of_algHom (A.map h).hom
  let k : A.obj V ⊗[R] M →ₗ[A.obj V] A.obj V :=
    eV.toLinearMap.comp (φ.app V).hom
  have hk : Function.Bijective k :=
    scalarExtensionLineMap_bijective R (A.obj U) (A.obj V) M e k (by
      intro m
      change eV (φ.app V ((1 : A.obj V) ⊗ₜ[R] m)) =
        (A.map h).hom (e ((1 : A.obj U) ⊗ₜ[R] m))
      have ht : (algebraTensorPresheaf A M).map h ((1 : A.obj U) ⊗ₜ[R] m) =
          (1 : A.obj V) ⊗ₜ[R] m := by
        simp only [algebraTensorPresheaf_map_tmul, map_one]
      exact (congrArg (fun x => eV (φ.app V x)) ht.symm).trans
        ((congrArg eV (PresheafOfModules.naturality_apply φ h
          ((1 : A.obj U) ⊗ₜ[R] m))).trans
          ((hEval _).trans (congrArg (A.map h).hom (he _)))))
  exact (eV.bijective.of_comp_iff' (φ.app V)).mp hk

end Ladic
