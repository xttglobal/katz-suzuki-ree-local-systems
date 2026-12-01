/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbTensorPresheaf
public import Mathlib.CategoryTheory.Adjunction.Basic

@[expose] public noncomputable section
open CategoryTheory Opposite TensorProduct
open scoped TensorProduct
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ CommRingCat.{w})

def abTensorUnitNat (F : Cᵒᵖ ⥤ Ab.{w}) :
    F ⟶ (abTensorPresheafObj R F).presheaf where
  app U := AddCommGrpCat.ofHom (abTensorUnit (R.obj U) (F.obj U))
  naturality {U V} f := by
    ext m
    change (1 : R.obj V) ⊗ₜ[ℤ] F.map f m =
      abTensorRestriction R F f ((1 : R.obj U) ⊗ₜ[ℤ] m)
    rw [abTensorRestriction_tmul, map_one]

def abTensorDesc {F : Cᵒᵖ ⥤ Ab.{w}}
    {M : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)}
    (α : F ⟶ M.presheaf) : abTensorPresheafObj R F ⟶ M where
  app U := abTensorLift (R.obj U) (F.obj U) (M.obj U) (α.app U).hom
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext (A := R.obj U) (R := ℤ)
    intro r m
    change abTensorLift (R.obj V) (F.obj V) (M.obj V) (α.app V).hom
        (abTensorRestriction R F f (r ⊗ₜ[ℤ] m)) =
      M.map f (abTensorLift (R.obj U) (F.obj U) (M.obj U) (α.app U).hom (r ⊗ₜ[ℤ] m))
    rw [abTensorRestriction_tmul]
    change @SMul.smul (R.obj V) (M.obj V) _ (R.map f r)
        (α.app V (F.map f m)) =
      M.map f (@SMul.smul (R.obj U) (M.obj U) _ r (α.app U m))
    calc
      _ = @SMul.smul (R.obj V) (M.obj V) _ (R.map f r)
          (M.map f (α.app U m)) :=
        congrArg (fun x : M.obj V => @SMul.smul (R.obj V) (M.obj V) _ (R.map f r) x)
          (ConcreteCategory.congr_hom (α.naturality f) m)
      _ = _ := (M.map_smul f r (α.app U m)).symm

def abTensorHomEquiv (F : Cᵒᵖ ⥤ Ab.{w})
    (M : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)) :
    (abTensorPresheafObj R F ⟶ M) ≃ (F ⟶ M.presheaf) where
  toFun ψ := abTensorUnitNat R F ≫ (PresheafOfModules.toPresheaf _).map ψ
  invFun := abTensorDesc R
  left_inv ψ := by
    ext U : 1
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext (A := R.obj U) (R := ℤ)
    intro r m
    change abTensorLift (R.obj U) (F.obj U) (M.obj U)
      ((abTensorUnitNat R F ≫ (PresheafOfModules.toPresheaf _).map ψ).app U).hom
        (r ⊗ₜ[ℤ] m) = ψ.app U (r ⊗ₜ[ℤ] m)
    change r • ψ.app U ((1 : R.obj U) ⊗ₜ[ℤ] m) = ψ.app U (r ⊗ₜ[ℤ] m)
    calc
      _ = ψ.app U (r • ((1 : R.obj U) ⊗ₜ[ℤ] m)) :=
        ((ψ.app U).hom.map_smul r _).symm
      _ = _ := congrArg (ψ.app U) (by
        change (r * 1) ⊗ₜ[ℤ] m = r ⊗ₜ[ℤ] m
        rw [mul_one])
  right_inv α := by
    ext U m
    change abTensorLift (R.obj U) (F.obj U) (M.obj U) (α.app U).hom
      ((1 : R.obj U) ⊗ₜ[ℤ] m) = α.app U m
    change @SMul.smul (R.obj U) (M.obj U) _ 1 (α.app U m) =
      (show M.obj U from α.app U m)
    exact one_smul _ _

/-- Pointwise integer tensor extension is left adjoint to the underlying
abelian-presheaf functor. -/
def abTensorPresheafAdjunction :
    abTensorPresheaf R ⊣ PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := abTensorHomEquiv R
    homEquiv_naturality_left_symm := fun {F G M} α β => by
      ext U : 1
      apply ModuleCat.hom_ext
      apply AlgebraTensorModule.ext (A := R.obj U) (R := ℤ)
      intro r m
      change abTensorLift (R.obj U) (F.obj U) (M.obj U) ((α ≫ β).app U).hom
          (r ⊗ₜ[ℤ] m) =
        abTensorLift (R.obj U) (G.obj U) (M.obj U) (β.app U).hom
          ((abTensorPresheafMap R α).app U (r ⊗ₜ[ℤ] m))
      rw [abTensorPresheafMap_tmul]
      rfl
    homEquiv_naturality_right := fun {F M N} ψ η => by
      change abTensorUnitNat R F ≫ (PresheafOfModules.toPresheaf _).map (ψ ≫ η) =
        (abTensorUnitNat R F ≫ (PresheafOfModules.toPresheaf _).map ψ) ≫
          (PresheafOfModules.toPresheaf _).map η
      rw [Functor.map_comp, Category.assoc] }

end Ladic
