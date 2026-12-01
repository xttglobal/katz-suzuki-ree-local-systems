/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensorPushforward
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

@[expose] public section

/-! # The canonical tensor comparison for inverse image
This file constructs the map by adjunction. Its invertibility requires
an additional proof; it is not included in the definition.
-/
open CategoryTheory MonoidalCategory
universe u v₁ w₁ v₂ w₂
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type v₁} [Category.{w₁} C] {D : Type v₂} [Category.{w₂} D]
  {F : C ⥤ D} {S : Cᵒᵖ ⥤ CommRingCat.{u}} {R : Dᵒᵖ ⥤ CommRingCat.{u}}
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} [F.IsContinuous J K]
  {hS : Presheaf.IsSheaf J (S ⋙ forget₂ CommRingCat RingCat)}
  {hR : Presheaf.IsSheaf K (R ⋙ forget₂ CommRingCat RingCat)}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  (φ : (⟨S ⋙ forget₂ _ _, hS⟩ : Sheaf J RingCat) ⟶
    (F.sheafPushforwardContinuous RingCat J K).obj ⟨R ⋙ forget₂ _ _, hR⟩)

noncomputable def moduleTensorPushforwardPair
    {M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩}
    {P Q : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (a : M ⟶ (SheafOfModules.pushforward φ).obj P)
    (b : N ⟶ (SheafOfModules.pushforward φ).obj Q) :
    moduleTensor M N ⟶ (SheafOfModules.pushforward φ).obj (moduleTensor P Q) :=
  moduleTensorMap a b ≫ moduleTensorPushforward φ P Q

theorem moduleTensorPushforwardPair_unit
    {M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩}
    {P Q : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (a : M ⟶ (SheafOfModules.pushforward φ).obj P)
    (b : N ⟶ (SheafOfModules.pushforward φ).obj Q) :
    moduleTensorUnit M N ≫ (moduleTensorPushforwardPair φ a b).val =
      (a.val ⊗ₘ b.val) ≫ presheafTensorPushforward φ.hom P.val Q.val ≫
        (PresheafOfModules.pushforward φ.hom).map (moduleTensorUnit P Q) := by
  change moduleTensorUnit _ _ ≫ (moduleTensorMap _ _).val ≫ _ = _
  rw [← Category.assoc, moduleTensorUnit_naturality, Category.assoc,
    moduleTensorPushforward_unit]

theorem moduleTensorPushforwardPair_naturality
    {M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩}
    {P P' Q Q' : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (a : M ⟶ (SheafOfModules.pushforward φ).obj P)
    (b : N ⟶ (SheafOfModules.pushforward φ).obj Q) (c : P ⟶ P') (d : Q ⟶ Q') :
    moduleTensorPushforwardPair φ (a ≫ (SheafOfModules.pushforward φ).map c)
        (b ≫ (SheafOfModules.pushforward φ).map d) =
      moduleTensorPushforwardPair φ a b ≫ (SheafOfModules.pushforward φ).map (moduleTensorMap c d) := by
  unfold moduleTensorPushforwardPair
  rw [← moduleTensorMap_comp, Category.assoc, moduleTensorPushforward_naturality,
    Category.assoc]

variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

noncomputable def moduleTensorPullbackMap
    {M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩}
    {P Q : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (a : (SheafOfModules.pullback φ).obj M ⟶ P)
    (b : (SheafOfModules.pullback φ).obj N ⟶ Q) :
    (SheafOfModules.pullback φ).obj (moduleTensor M N) ⟶ moduleTensor P Q :=
  ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _).symm
    (moduleTensorPushforwardPair φ
      ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ a)
      ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ b))

theorem moduleTensorPullbackMap_adjunct
    {M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩}
    {P Q : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (a : (SheafOfModules.pullback φ).obj M ⟶ P)
    (b : (SheafOfModules.pullback φ).obj N ⟶ Q) :
    (SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ (moduleTensorPullbackMap φ a b) =
      moduleTensorPushforwardPair φ
        ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ a)
        ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ b) :=
  Equiv.apply_symm_apply _ _

theorem moduleTensorPullbackMap_naturality
    {M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩}
    {P P' Q Q' : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (a : (SheafOfModules.pullback φ).obj M ⟶ P)
    (b : (SheafOfModules.pullback φ).obj N ⟶ Q) (c : P ⟶ P') (d : Q ⟶ Q') :
    moduleTensorPullbackMap φ (a ≫ c) (b ≫ d) =
      moduleTensorPullbackMap φ a b ≫ moduleTensorMap c d := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, moduleTensorPullbackMap_adjunct,
    moduleTensorPullbackMap_adjunct, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right, moduleTensorPushforwardPair_naturality]

noncomputable def moduleTensorPullbackComparison
    (M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩) :
    (SheafOfModules.pullback φ).obj (moduleTensor M N) ⟶
      moduleTensor ((SheafOfModules.pullback φ).obj M) ((SheafOfModules.pullback φ).obj N) :=
  moduleTensorPullbackMap φ (𝟙 _) (𝟙 _)

theorem moduleTensorPullbackComparison_comp
    {M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩}
    {P Q : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (a : (SheafOfModules.pullback φ).obj M ⟶ P)
    (b : (SheafOfModules.pullback φ).obj N ⟶ Q) :
    moduleTensorPullbackComparison φ M N ≫ moduleTensorMap a b = moduleTensorPullbackMap φ a b := by
  simpa only [moduleTensorPullbackComparison, Category.id_comp] using
    (moduleTensorPullbackMap_naturality φ (𝟙 _) (𝟙 _) a b).symm
end Ladic
