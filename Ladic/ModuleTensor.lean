/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

@[expose] public section

/-! # Tensor product of sheaves of modules
The tensor is the sheafification of the sectionwise tensor, as in
Stacks, Modules on Sites, Section 18.26 (tag 03EK).
-/
open CategoryTheory MonoidalCategory
universe u v w
namespace Ladic
variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
  {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat)}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}]

noncomputable def moduleTensor
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩ :=
  (PresheafOfModules.sheafification (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).obj (M.val ⊗ N.val)

set_option backward.isDefEq.respectTransparency false in
/-- Maps out of the sheaf tensor are exactly maps from its sectionwise
tensor presheaf into the target sheaf. -/
noncomputable def moduleTensorHomEquiv
    (M N P : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    (moduleTensor M N ⟶ P) ≃ (M.val ⊗ N.val ⟶ P.val) :=
  PresheafOfModules.sheafificationHomEquiv
    (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))
    (P := M.val ⊗ N.val) (F := P)

noncomputable def moduleTensorMap
    {M M' N N' : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (f : M ⟶ M') (g : N ⟶ N') : moduleTensor M N ⟶ moduleTensor M' N' :=
  (PresheafOfModules.sheafification (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).map (f.val ⊗ₘ g.val)

noncomputable def moduleTensorIso
    {M M' N N' : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (f : M ≅ M') (g : N ≅ N') : moduleTensor M N ≅ moduleTensor M' N' :=
  (PresheafOfModules.sheafification (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).mapIso
    (tensorIso ((SheafOfModules.forget _).mapIso f) ((SheafOfModules.forget _).mapIso g))

set_option backward.isDefEq.respectTransparency false in
noncomputable def moduleTensorLeftUnit
    (M : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    moduleTensor (SheafOfModules.unit _) M ≅ M :=
  (PresheafOfModules.sheafification (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).mapIso (λ_ M.val) ≪≫
    asIso ((PresheafOfModules.sheafificationAdjunction (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).counit.app M)

set_option backward.isDefEq.respectTransparency false in
noncomputable def moduleTensorRightUnit
    (M : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    moduleTensor M (SheafOfModules.unit _) ≅ M :=
  (PresheafOfModules.sheafification (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).mapIso (ρ_ M.val) ≪≫
    asIso ((PresheafOfModules.sheafificationAdjunction (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).counit.app M)

noncomputable def moduleTensorTrivialization
    {M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (f : M ≅ SheafOfModules.unit _) (g : N ≅ SheafOfModules.unit _) :
    moduleTensor M N ≅ SheafOfModules.unit _ :=
  moduleTensorIso f g ≪≫ moduleTensorLeftUnit _
end Ladic
