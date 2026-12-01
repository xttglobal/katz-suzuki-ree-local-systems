/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbTensorAdjunction
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

@[expose] public noncomputable section
open CategoryTheory Opposite TensorProduct
open scoped TensorProduct
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The explicit pointwise tensor map is the usual integer-linear tensor
map. This identifies the construction to which flatness applies. -/
theorem abTensorPresheafMap_eq_lTensor {F G : Cᵒᵖ ⥤ Ab.{w}} (α : F ⟶ G)
    (U : Cᵒᵖ) (x : (R.obj U) ⊗[ℤ] (F.obj U)) :
    (abTensorPresheafMap R α).app U x =
      ((α.app U).hom.toIntLinearMap.lTensor (R.obj U)) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => rw [abTensorPresheafMap_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Flatness of every section ring over ℤ makes the tensor extension
preserve monomorphisms of abelian presheaves. -/
theorem abTensorPresheaf_preservesMonomorphisms
    (hflat : ∀ U : Cᵒᵖ, Module.Flat ℤ (R.obj U)) :
    (abTensorPresheaf R).PreservesMonomorphisms where
  preserves {F G} α hα := by
    letI := hα
    apply PresheafOfModules.mono_of_injective
    intro U
    letI := hflat U
    have ha : Function.Injective (α.app U).hom.toIntLinearMap :=
      (AddCommGrpCat.mono_iff_injective (α.app U)).mp inferInstance
    have ht := Module.Flat.lTensor_preserves_injective_linearMap
      (M := R.obj U) (α.app U).hom.toIntLinearMap ha
    intro x y hxy
    apply ht
    rw [← abTensorPresheafMap_eq_lTensor R α U x, ← abTensorPresheafMap_eq_lTensor R α U y]
    exact hxy

variable {J : GrothendieckTopology C}
  (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
  [HasWeakSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

/-- Module sheafification of the pointwise integer tensor product. -/
def abTensorSheaf :
    Sheaf J Ab.{w} ⥤ SheafOfModules.{w} (⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩ : Sheaf J RingCat.{w}) :=
  sheafToPresheaf J Ab.{w} ⋙ abTensorPresheaf R ⋙
    PresheafOfModules.sheafification (𝟙 (R ⋙ forget₂ CommRingCat RingCat))

def abTensorPresheafToSheafAdjunction :
    abTensorPresheaf R ⋙
      PresheafOfModules.sheafification (R := (⟨_, hR⟩ : Sheaf J RingCat.{w}))
        (𝟙 (R ⋙ forget₂ CommRingCat RingCat)) ⊣
    SheafOfModules.toSheaf.{w} (⟨_, hR⟩ : Sheaf J RingCat.{w}) ⋙ sheafToPresheaf J Ab.{w} :=
  ((abTensorPresheafAdjunction R).comp
    (PresheafOfModules.sheafificationAdjunction
      (R := (⟨_, hR⟩ : Sheaf J RingCat.{w}))
      (𝟙 (R ⋙ forget₂ CommRingCat RingCat)))).ofNatIsoRight (Iso.refl _)

/-- Constructed adjunction to the underlying abelian-sheaf functor. -/
def abTensorSheafAdjunction :
    abTensorSheaf R hR ⊣ SheafOfModules.toSheaf.{w} (⟨_, hR⟩ : Sheaf J RingCat.{w}) :=
  (abTensorPresheafToSheafAdjunction R hR).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J Ab.{w}) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _)

variable [HasSheafify J Ab.{w}]

/-- Module sheafification is left exact, so pointwise integer flatness
gives monomorphism preservation for the tensor-sheaf adjoint. -/
theorem abTensorSheaf_preservesMonomorphisms
    (hflat : ∀ U : Cᵒᵖ, Module.Flat ℤ (R.obj U)) :
    (abTensorSheaf R hR).PreservesMonomorphisms := by
  letI := abTensorPresheaf_preservesMonomorphisms R hflat
  unfold abTensorSheaf
  infer_instance

/-- The underlying abelian sheaf of an injective module sheaf is injective
when the section rings are integer-flat. -/
theorem moduleToSheaf_preservesInjectives_of_int_flat
    (hflat : ∀ U : Cᵒᵖ, Module.Flat ℤ (R.obj U)) :
    (SheafOfModules.toSheaf.{w} (⟨_, hR⟩ : Sheaf J RingCat.{w})).PreservesInjectiveObjects := by
  letI := abTensorSheaf_preservesMonomorphisms R hR hflat
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (abTensorSheafAdjunction R hR)

end Ladic
