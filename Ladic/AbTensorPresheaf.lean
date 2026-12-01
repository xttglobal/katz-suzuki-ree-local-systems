/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Module.NatInt

@[expose] public noncomputable section
open CategoryTheory Opposite TensorProduct
open scoped TensorProduct
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Integer tensor extension of an additive map, linear over the target ring. -/
def abTensorLift (A : Type w) [CommRing A] (F : Ab.{w})
    (M : ModuleCat.{w} A) (α : F →+ M) : ModuleCat.of A (A ⊗[ℤ] F) ⟶ M :=
  ModuleCat.ofHom (AlgebraTensorModule.lift
    ((LinearMap.id : A →ₗ[A] A).smulRight α.toIntLinearMap))

@[simp] theorem abTensorLift_tmul (A : Type w) [CommRing A] (F : Ab.{w})
    (M : ModuleCat.{w} A) (α : F →+ M) (r : A) (m : F) :
    abTensorLift A F M α (r ⊗ₜ[ℤ] m) = r • α m := by
  simp [abTensorLift]

def abTensorUnit (A : Type w) [CommRing A] (F : Ab.{w}) : F →+ A ⊗[ℤ] F :=
  (TensorProduct.mk ℤ A F 1).toAddMonoidHom

variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ CommRingCat.{w})

def abTensorObj (F : Cᵒᵖ ⥤ Ab.{w}) (U : Cᵒᵖ) : ModuleCat.{w} (R.obj U) :=
  ModuleCat.of (R.obj U) ((R.obj U) ⊗[ℤ] (F.obj U))

def abTensorRestriction (F : Cᵒᵖ ⥤ Ab.{w}) {U V : Cᵒᵖ} (f : U ⟶ V) :
    abTensorObj R F U ⟶
      (ModuleCat.restrictScalars (R.map f).hom).obj (abTensorObj R F V) :=
  abTensorLift (R.obj U) (F.obj U) _
    ((abTensorUnit (R.obj V) (F.obj V)).comp (F.map f).hom)

@[simp] theorem abTensorRestriction_tmul (F : Cᵒᵖ ⥤ Ab.{w})
    {U V : Cᵒᵖ} (f : U ⟶ V) (r : R.obj U) (m : F.obj U) :
    abTensorRestriction R F f (r ⊗ₜ[ℤ] m) = R.map f r ⊗ₜ[ℤ] F.map f m := by
  change (R.map f r * 1) ⊗ₜ[ℤ] F.map f m = _
  rw [mul_one]

/-- The pointwise tensor presheaf U ↦ R(U) ⊗ℤ F(U), with its semilinear
restriction maps. -/
def abTensorPresheafObj (F : Cᵒᵖ ⥤ Ab.{w}) :
    PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat) where
  obj := abTensorObj R F
  map := abTensorRestriction R F
  map_id U := by
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext
    intro r m
    change abTensorRestriction R F (𝟙 U) (r ⊗ₜ[ℤ] m) = r ⊗ₜ[ℤ] m
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext
    intro r m
    change abTensorRestriction R F (f ≫ g) (r ⊗ₜ[ℤ] m) =
      abTensorRestriction R F g (abTensorRestriction R F f (r ⊗ₜ[ℤ] m))
    simp [Functor.map_comp]

def abTensorPresheafMap {F G : Cᵒᵖ ⥤ Ab.{w}} (α : F ⟶ G) :
    abTensorPresheafObj R F ⟶ abTensorPresheafObj R G where
  app U := abTensorLift (R.obj U) (F.obj U) (abTensorObj R G U)
    ((abTensorUnit (R.obj U) (G.obj U)).comp (α.app U).hom)
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext (A := R.obj U) (R := ℤ)
    intro r m
    change abTensorLift (R.obj V) (F.obj V) (abTensorObj R G V)
        ((abTensorUnit (R.obj V) (G.obj V)).comp (α.app V).hom)
          (abTensorRestriction R F f (r ⊗ₜ[ℤ] m)) =
      abTensorRestriction R G f
        (abTensorLift (R.obj U) (F.obj U) (abTensorObj R G U)
          ((abTensorUnit (R.obj U) (G.obj U)).comp (α.app U).hom) (r ⊗ₜ[ℤ] m))
    rw [abTensorRestriction_tmul]
    change (R.map f r * 1) ⊗ₜ[ℤ] α.app V (F.map f m) =
      abTensorRestriction R G f ((r * 1) ⊗ₜ[ℤ] α.app U m)
    rw [mul_one, mul_one, abTensorRestriction_tmul]
    exact congrArg (fun t => R.map f r ⊗ₜ[ℤ] t)
      (ConcreteCategory.congr_hom (α.naturality f) m)

@[simp] theorem abTensorPresheafMap_tmul {F G : Cᵒᵖ ⥤ Ab.{w}} (α : F ⟶ G)
    (U : Cᵒᵖ) (r : R.obj U) (m : F.obj U) :
    (abTensorPresheafMap R α).app U (r ⊗ₜ[ℤ] m) = r ⊗ₜ[ℤ] α.app U m := by
  change (r * 1) ⊗ₜ[ℤ] α.app U m = _
  rw [mul_one]

def abTensorPresheaf :
    (Cᵒᵖ ⥤ Ab.{w}) ⥤ PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat) where
  obj := abTensorPresheafObj R
  map := abTensorPresheafMap R
  map_id F := by
    ext U : 1
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext (A := R.obj U) (R := ℤ)
    intro r m
    change (abTensorPresheafMap R (𝟙 F)).app U (r ⊗ₜ[ℤ] m) = r ⊗ₜ[ℤ] m
    rw [abTensorPresheafMap_tmul]
    rfl
  map_comp α β := by
    ext U : 1
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext (A := R.obj U) (R := ℤ)
    intro r m
    change (abTensorPresheafMap R (α ≫ β)).app U (r ⊗ₜ[ℤ] m) =
      (abTensorPresheafMap R β).app U ((abTensorPresheafMap R α).app U (r ⊗ₜ[ℤ] m))
    simp only [abTensorPresheafMap_tmul]
    rfl

end Ladic
