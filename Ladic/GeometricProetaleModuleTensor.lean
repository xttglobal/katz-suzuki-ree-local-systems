/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public noncomputable section

universe u v w t
namespace Ladic
open CategoryTheory Opposite TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type w} [Category.{t} C] {R : Type u} [CommRing R]
  (A : Cᵒᵖ ⥤ CommAlgCat.{v} R)

/-- The coefficient ring of a presheaf of commutative R-algebras. -/
abbrev algebraCoefficientPresheaf : Cᵒᵖ ⥤ RingCat.{v} :=
  A ⋙ forget₂ _ CommRingCat ⋙ forget₂ _ RingCat

variable (M : Type u) [AddCommGroup M] [Module R M]

/-- The scalar-extension presheaf. Its value is A(U) tensor M; no
sheafification or change of the section modules occurs here. -/
def algebraTensorPresheaf : PresheafOfModules.{max u v} (algebraCoefficientPresheaf A) where
  obj U := ModuleCat.of (A.obj U) (A.obj U ⊗[R] M)
  map {U V} f := ModuleCat.ofHom
    (X := ModuleCat.of (A.obj U) (A.obj U ⊗[R] M))
    (Y := (ModuleCat.restrictScalars (A.map f).hom.toRingHom).obj
      (ModuleCat.of (A.obj V) (A.obj V ⊗[R] M)))
    { toFun := TensorProduct.map (A.map f).hom.toLinearMap LinearMap.id
      map_add' := map_add _
      map_smul' := by
        intro a x
        change TensorProduct.map (A.map f).hom.toLinearMap LinearMap.id (a • x) =
          (A.map f).hom a • TensorProduct.map (A.map f).hom.toLinearMap LinearMap.id x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul b m => simp [TensorProduct.smul_tmul', smul_eq_mul]
        | add x y hx hy => simp [smul_add, hx, hy] }
  map_id U := by
    ext x
    change TensorProduct.map (A.map (𝟙 U)).hom.toLinearMap LinearMap.id x = x
    rw [A.map_id]
    change TensorProduct.map (LinearMap.id : A.obj U →ₗ[R] A.obj U)
      (LinearMap.id : M →ₗ[R] M) x = x
    rw [TensorProduct.map_id]
    rfl
  map_comp f g := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => simp
    | add x y hx hy => simp_all

@[simp] theorem algebraTensorPresheaf_map_tmul {U V : Cᵒᵖ} (f : U ⟶ V)
    (a : A.obj U) (m : M) :
    (algebraTensorPresheaf A M).map f (a ⊗ₜ[R] m) =
      (A.map f).hom a ⊗ₜ[R] m := rfl

variable {M} {N : Type u} [AddCommGroup N] [Module R N]

/-- Scalar extension of a linear map, simultaneously on all objects. -/
def algebraTensorPresheafMap (g : M →ₗ[R] N) :
    algebraTensorPresheaf A M ⟶ algebraTensorPresheaf A N where
  app U := ModuleCat.ofHom (AlgebraTensorModule.map (LinearMap.id : A.obj U →ₗ[A.obj U] A.obj U) g)
  naturality f := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => rfl
    | add x y hx hy => simp_all

@[simp] theorem algebraTensorPresheafMap_tmul (g : M →ₗ[R] N) (U : Cᵒᵖ)
    (a : A.obj U) (m : M) :
    (algebraTensorPresheafMap A g).app U (a ⊗ₜ[R] m) = a ⊗ₜ[R] g m := rfl

theorem algebraTensorPresheafMap_comp {P : Type u} [AddCommGroup P] [Module R P]
    (g : M →ₗ[R] N) (h : N →ₗ[R] P) :
    algebraTensorPresheafMap A g ≫ algebraTensorPresheafMap A h =
      algebraTensorPresheafMap A (h.comp g) := by
  ext U x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rfl
  | add x y hx hy => simp_all

@[simp] theorem algebraTensorPresheafMap_id :
    algebraTensorPresheafMap A (LinearMap.id : M →ₗ[R] M) = 𝟙 _ := by
  ext U x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rfl
  | add x y hx hy => simp_all

end Ladic
