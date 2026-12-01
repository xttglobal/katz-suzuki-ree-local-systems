/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensorPullback
public import Ladic.ModuleTensorRestrictionSections

@[expose] public section

/-! # Pure sections in tensor pairings and local trivializations -/
open CategoryTheory MonoidalCategory
universe u v w v' w'
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
section Pair
variable {C : Type v} [Category.{w} C] {D : Type v'} [Category.{w'} D]
  {F : C ⥤ D} {S : Cᵒᵖ ⥤ CommRingCat.{u}} {R : Dᵒᵖ ⥤ CommRingCat.{u}}
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} [F.IsContinuous J K]
  {hS : Presheaf.IsSheaf J (S ⋙ forget₂ CommRingCat RingCat)}
  {hR : Presheaf.IsSheaf K (R ⋙ forget₂ CommRingCat RingCat)}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  (φ : (⟨S ⋙ forget₂ _ _, hS⟩ : Sheaf J RingCat) ⟶
    (F.sheafPushforwardContinuous RingCat J K).obj ⟨R ⋙ forget₂ _ _, hR⟩)

theorem moduleTensorPushforwardPair_tmul
    {M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩}
    {P Q : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (a : M ⟶ (SheafOfModules.pushforward φ).obj P)
    (b : N ⟶ (SheafOfModules.pushforward φ).obj Q)
    (X : Cᵒᵖ) (m : M.val.obj X) (n : N.val.obj X) :
    (moduleTensorPushforwardPair φ a b).val.app X
        ((moduleTensorUnit M N).app X (m ⊗ₜ[S.obj X] n)) =
      (moduleTensorUnit P Q).app (F.op.obj X)
        (a.val.app X m ⊗ₜ[R.obj (F.op.obj X)] b.val.app X n) := by
  have h := congrArg (fun g => g.app X) (moduleTensorPushforwardPair_unit φ a b)
  have hh := ConcreteCategory.congr_hom h (m ⊗ₜ[S.obj X] n)
  calc
    _ = (((PresheafOfModules.pushforward φ.hom).map (moduleTensorUnit P Q)).app X)
        ((presheafTensorPushforward φ.hom P.val Q.val).app X
          ((a.val.app X ⊗ₘ b.val.app X) (m ⊗ₜ[S.obj X] n))) := hh
    _ = (moduleTensorUnit P Q).app (F.op.obj X)
        ((presheafTensorPushforward φ.hom P.val Q.val).app X
          (a.val.app X m ⊗ₜ[S.obj X] b.val.app X n)) := rfl
    _ = _ := congrArg ((moduleTensorUnit P Q).app (F.op.obj X))
      (presheafTensorPushforward_tmul (S := S) (R := R) φ.hom P.val Q.val X _ _)

end Pair

section Local
variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
  {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat)}
  (U : C)
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [∀ (F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}),
    (Over.forget U).op.HasPointwiseRightKanExtension F]

theorem moduleTensorLocalTrivialization_tmul
    {M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (e : M.over U ≅ SheafOfModules.unit _) (f : N.over U ≅ SheafOfModules.unit _)
    (W : (Over U)ᵒᵖ)
    (m : M.val.obj ((Over.forget U).op.obj W)) (n : N.val.obj ((Over.forget U).op.obj W)) :
    (moduleTensorLocalTrivialization U e f).hom.val.app W
        ((moduleTensorUnit M N).app ((Over.forget U).op.obj W)
          (m ⊗ₜ[R.obj ((Over.forget U).op.obj W)] n)) =
      @Mul.mul (R.obj ((Over.forget U).op.obj W)) inferInstance
        (e.hom.val.app W m) (f.hom.val.app W n) := by
  have hh := moduleTensorLocalTrivialization_unit_apply U e f W
    (m ⊗ₜ[R.obj ((Over.forget U).op.obj W)] n)
  calc
    _ = (λ_ (ModuleCat.of (R.obj ((Over.forget U).op.obj W))
        (R.obj ((Over.forget U).op.obj W)))).hom
          ((e.hom.val.app W ⊗ₘ f.hom.val.app W)
            (m ⊗ₜ[R.obj ((Over.forget U).op.obj W)] n)) := hh
    _ = _ := rfl

end Local
end Ladic
