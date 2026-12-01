/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleTensor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Tensor and unit comparisons for scalar-extension presheaves.
Naturality is checked on pure tensors through the given coefficient maps. -/

@[expose] public noncomputable section
universe u v w
namespace Ladic
open CategoryTheory Opposite TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type v} [Category.{w} C] {R : Type u} [CommRing R]
  (A : Cᵒᵖ ⥤ CommAlgCat.{u+1} R)
  (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def algebraTensorPresheafTensorIso :
    algebraTensorPresheaf A (M ⊗[R] N) ≅
      PresheafOfModules.Monoidal.tensorObj (R := A ⋙ forget₂ _ CommRingCat)
        (algebraTensorPresheaf A M) (algebraTensorPresheaf A N) :=
  PresheafOfModules.isoMk
    (fun U => (AlgebraTensorModule.distribBaseChange R (A.obj U) M N).toModuleIso)
    (by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change AlgebraTensorModule.distribBaseChange R (A.obj V) M N
        ((algebraTensorPresheaf A (M ⊗[R] N)).map f x) =
        (PresheafOfModules.Monoidal.tensorObj (R := A ⋙ forget₂ _ CommRingCat)
          (algebraTensorPresheaf A M) (algebraTensorPresheaf A N)).map f
            (AlgebraTensorModule.distribBaseChange R (A.obj U) M N x)
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a z =>
        induction z using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul m n =>
          change (((A.map f).hom a) ⊗ₜ[R] m) ⊗ₜ[A.obj V] ((1 : A.obj V) ⊗ₜ[R] n) =
            (((A.map f).hom a) ⊗ₜ[R] m) ⊗ₜ[A.obj V]
              (((A.map f).hom (1 : A.obj U)) ⊗ₜ[R] n)
          rw [map_one])

def algebraTensorPresheafUnitIso :
    algebraTensorPresheaf A R ≅ PresheafOfModules.unit (algebraCoefficientPresheaf A) :=
  PresheafOfModules.isoMk
    (fun U => (AlgebraTensorModule.rid R (A.obj U) (A.obj U)).toModuleIso)
    (by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change AlgebraTensorModule.rid R (A.obj V) (A.obj V)
        ((algebraTensorPresheaf A R).map f x) =
        (A.map f).hom (AlgebraTensorModule.rid R (A.obj U) (A.obj U) x)
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a r =>
        change r • (A.map f).hom a = (A.map f).hom (r • a)
        exact ((A.map f).hom.toLinearMap.map_smul r a).symm)

end Ladic
