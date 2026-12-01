/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensor
public import Ladic.ModuleSheafificationRestriction

@[expose] public section

/-! # Restriction and local trivializations of tensor products -/
open CategoryTheory MonoidalCategory
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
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

noncomputable def moduleTensorRestrictionIso
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    (moduleTensor M N).over U ≅
      moduleTensor (R := (Over.forget U).op ⋙ R) (M.over U) (N.over U) := by
  exact (moduleSheafificationRestrictionIso ⟨R ⋙ forget₂ _ _, hR⟩ U (M.val ⊗ N.val)).symm

noncomputable def moduleTensorLocalTrivialization
    {M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (f : M.over U ≅ SheafOfModules.unit _) (g : N.over U ≅ SheafOfModules.unit _) :
    (moduleTensor M N).over U ≅ SheafOfModules.unit _ :=
  moduleTensorRestrictionIso U M N ≪≫ moduleTensorTrivialization f g
end Ladic
