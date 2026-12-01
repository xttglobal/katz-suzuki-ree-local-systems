/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent

@[expose] public noncomputable section

universe u
namespace Ladic
open CategoryTheory TensorProduct
open scoped ChangeOfRings

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Identity on elements, with scalar compatibility proved from the tower. -/
def nativeScalarRestrictionEquiv (M : Type u) [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] :
    M ≃ₗ[R] (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S M) where
  toAddEquiv := AddEquiv.refl M
  map_smul' r m := by
    change (r • m : M) = algebraMap R S r • m
    exact (IsScalarTower.algebraMap_smul S r m).symm

/-- The scalar-extension functor agrees with the tensor product by an
explicit linear isomorphism, not definitional equality. -/
def scalarExtensionTensorIso (M : ModuleCat.{u} R) :
    ModuleCat.of S (S ⊗[R] M) ≅ (ModuleCat.extendScalars (algebraMap R S)).obj M := by
  let P : ModuleCat.{u} R :=
    (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  letI : Module S P := inferInstanceAs (Module S S)
  letI : IsScalarTower R S P :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (AlgebraTensorModule.congr (R := R) (A := S)
    (M := S) (P := P) (LinearEquiv.refl S S) (LinearEquiv.refl R M)).toModuleIso

@[simp]
theorem scalarExtensionTensorIso_hom_tmul (M : ModuleCat.{u} R) (s : S) (m : M) :
    (scalarExtensionTensorIso R S M).hom (s ⊗ₜ[R] m) =
      s ⊗ₜ[R,algebraMap R S] m := rfl

/-- Tensor description of the extension/restriction comonad. Both scalar
restrictions are explicitly transported. -/
def nativeComonadTensorIso (M : Type u) [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] :
    ModuleCat.of S (S ⊗[R] M) ≅
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).toComonad.obj
        (ModuleCat.of S M) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl S S)
    (nativeScalarRestrictionEquiv R S M)).toModuleIso ≪≫
      scalarExtensionTensorIso R S
        ((ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S M))

@[simp]
theorem nativeComonadTensorIso_hom_tmul (M : Type u) [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] (s : S) (m : M) :
    (nativeComonadTensorIso R S M).hom (s ⊗ₜ[R] m) =
      s ⊗ₜ[R,algebraMap R S]
        (show (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S M) from m) :=
  rfl

/-- Naturality of the tensor comparison. -/
@[reassoc]
theorem nativeComonadTensorIso_naturality
    (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S M] [IsScalarTower R S M]
    [Module R N] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[S] N) :
    ModuleCat.ofHom (AlgebraTensorModule.lTensor S S (f.restrictScalars R)) ≫
        (nativeComonadTensorIso R S N).hom =
      (nativeComonadTensorIso R S M).hom ≫
        (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).toComonad.map
          (ModuleCat.ofHom f) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m => rfl

end Ladic
