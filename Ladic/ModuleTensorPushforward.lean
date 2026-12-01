/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensorSections
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

@[expose] public section

/-! # The tensor comparison for direct image
The map is induced by the sectionwise balanced map `m ⊗ n ↦ m ⊗ n`.
-/
open CategoryTheory MonoidalCategory
universe u v₁ w₁ v₂ w₂
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type v₁} [Category.{w₁} C] {D : Type v₂} [Category.{w₂} D]
  {F : C ⥤ D} {S : Cᵒᵖ ⥤ CommRingCat.{u}} {R : Dᵒᵖ ⥤ CommRingCat.{u}}

noncomputable def presheafTensorPushforward
    (φ : S ⋙ forget₂ _ RingCat ⟶ F.op ⋙ R ⋙ forget₂ _ RingCat)
    (M N : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :
    (PresheafOfModules.pushforward φ).obj M ⊗ (PresheafOfModules.pushforward φ).obj N ⟶
      (PresheafOfModules.pushforward φ).obj (M ⊗ N) where
  app X := Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (φ.app X).hom)
    (M.obj (F.op.obj X)) (N.obj (F.op.obj X))
  naturality {X Y} f := ModuleCat.MonoidalCategory.tensor_ext (fun m n ↦ by
    dsimp
    erw [PresheafOfModules.Monoidal.tensorObj_map_tmul,
      ModuleCat.restrictScalars_μ_tmul]
    change M.map (F.op.map f) m ⊗ₜ[R.obj (F.op.obj Y)] N.map (F.op.map f) n = _
    erw [ModuleCat.restrictScalars_μ_tmul]
    rfl)

@[simp] theorem presheafTensorPushforward_tmul
    (φ : S ⋙ forget₂ _ RingCat ⟶ F.op ⋙ R ⋙ forget₂ _ RingCat)
    (M N : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (X : Cᵒᵖ)
    (m : M.obj (F.op.obj X)) (n : N.obj (F.op.obj X)) :
    (presheafTensorPushforward φ M N).app X (m ⊗ₜ[S.obj X] n) =
      m ⊗ₜ[R.obj (F.op.obj X)] n := by
  exact ModuleCat.restrictScalars_μ_tmul (R := S.obj X) (S := R.obj (F.op.obj X))
    (φ.app X).hom (M.obj (F.op.obj X)) (N.obj (F.op.obj X)) m n

theorem presheafTensorPushforward_naturality
    (φ : S ⋙ forget₂ _ RingCat ⟶ F.op ⋙ R ⋙ forget₂ _ RingCat)
    {M M' N N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (a : M ⟶ M') (b : N ⟶ N') :
    (((PresheafOfModules.pushforward φ).map a) ⊗ₘ ((PresheafOfModules.pushforward φ).map b)) ≫
        presheafTensorPushforward φ M' N' =
      presheafTensorPushforward φ M N ≫ (PresheafOfModules.pushforward φ).map (a ⊗ₘ b) := by
  ext X : 1
  exact Functor.LaxMonoidal.μ_natural
    (ModuleCat.restrictScalars (R := S.obj X) (S := R.obj (F.op.obj X)) (φ.app X).hom)
    (a.app (F.op.obj X)) (b.app (F.op.obj X))

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [F.IsContinuous J K]
  {hS : Presheaf.IsSheaf J (S ⋙ forget₂ CommRingCat RingCat)}
  {hR : Presheaf.IsSheaf K (R ⋙ forget₂ CommRingCat RingCat)}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]

noncomputable def moduleTensorPushforward
    (φ : (⟨S ⋙ forget₂ _ _, hS⟩ : Sheaf J RingCat) ⟶
      (F.sheafPushforwardContinuous RingCat J K).obj ⟨R ⋙ forget₂ _ _, hR⟩)
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    moduleTensor ((SheafOfModules.pushforward φ).obj M) ((SheafOfModules.pushforward φ).obj N) ⟶
      (SheafOfModules.pushforward φ).obj (moduleTensor M N) :=
  (moduleTensorHomEquiv _ _ _).symm
    (presheafTensorPushforward φ.hom M.val N.val ≫
      (PresheafOfModules.pushforward φ.hom).map (moduleTensorUnit M N))

theorem moduleTensorPushforward_unit
    (φ : (⟨S ⋙ forget₂ _ _, hS⟩ : Sheaf J RingCat) ⟶
      (F.sheafPushforwardContinuous RingCat J K).obj ⟨R ⋙ forget₂ _ _, hR⟩)
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    moduleTensorUnit _ _ ≫ (moduleTensorPushforward φ M N).val =
      presheafTensorPushforward φ.hom M.val N.val ≫
        (PresheafOfModules.pushforward φ.hom).map (moduleTensorUnit M N) :=
  moduleTensorUnit_desc _ _ _ _
theorem moduleTensorPushforward_naturality
    (φ : (⟨S ⋙ forget₂ _ _, hS⟩ : Sheaf J RingCat) ⟶
      (F.sheafPushforwardContinuous RingCat J K).obj ⟨R ⋙ forget₂ _ _, hR⟩)
    {M M' N N' : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩} (a : M ⟶ M') (b : N ⟶ N') :
    moduleTensorMap ((SheafOfModules.pushforward φ).map a) ((SheafOfModules.pushforward φ).map b) ≫
        moduleTensorPushforward φ M' N' =
      moduleTensorPushforward φ M N ≫ (SheafOfModules.pushforward φ).map (moduleTensorMap a b) := by
  apply moduleTensor_hom_ext
  change moduleTensorUnit _ _ ≫ (moduleTensorMap _ _).val ≫ _ =
    moduleTensorUnit _ _ ≫ (moduleTensorPushforward _ _ _).val ≫ _
  rw [← Category.assoc, moduleTensorUnit_naturality, Category.assoc,
    moduleTensorPushforward_unit]
  rw [← Category.assoc (moduleTensorUnit _ _) (moduleTensorPushforward φ M N).val,
    moduleTensorPushforward_unit]
  simp only [SheafOfModules.pushforward_map_val]
  rw [Category.assoc, ← Functor.map_comp, moduleTensorUnit_naturality, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  rw [presheafTensorPushforward_naturality]
end Ladic
