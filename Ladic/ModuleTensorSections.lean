/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensor

@[expose] public section

/-! # Sections generating the sheaf tensor product -/
open CategoryTheory MonoidalCategory
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
  {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat)}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}]

noncomputable def moduleTensorUnit
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    M.val ⊗ N.val ⟶ (moduleTensor M N).val :=
  (PresheafOfModules.sheafificationAdjunction
    (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).unit.app (M.val ⊗ N.val)

theorem moduleTensorHomEquiv_apply
    (M N P : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) (f : moduleTensor M N ⟶ P) :
    moduleTensorHomEquiv M N P f = moduleTensorUnit M N ≫ f.val := rfl

theorem moduleTensorUnit_desc
    (M N P : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) (f : M.val ⊗ N.val ⟶ P.val) :
    moduleTensorUnit M N ≫ ((moduleTensorHomEquiv M N P).symm f).val = f :=
  (moduleTensorHomEquiv M N P).apply_symm_apply f

theorem moduleTensor_hom_ext
    {M N P : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    {f g : moduleTensor M N ⟶ P}
    (h : moduleTensorUnit M N ≫ f.val = moduleTensorUnit M N ≫ g.val) : f = g :=
  (moduleTensorHomEquiv M N P).injective h

theorem moduleTensorUnit_naturality
    {M M' N N' : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (f : M ⟶ M') (g : N ⟶ N') :
    moduleTensorUnit M N ≫ (moduleTensorMap f g).val =
      (f.val ⊗ₘ g.val) ≫ moduleTensorUnit M' N' :=
  ((PresheafOfModules.sheafificationAdjunction
    (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).unit.naturality (f.val ⊗ₘ g.val)).symm

theorem moduleTensorUnit_leftUnit
    (M : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    moduleTensorUnit (SheafOfModules.unit _) M ≫ (moduleTensorLeftUnit M).hom.val =
      (λ_ M.val).hom := by
  let L := PresheafOfModules.sheafification
    (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))
  let G := SheafOfModules.forget ⟨R ⋙ forget₂ _ _, hR⟩ ⋙
    PresheafOfModules.restrictScalars (𝟙 (R ⋙ forget₂ _ _))
  let A := PresheafOfModules.sheafificationAdjunction
    (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))
  change A.unit.app _ ≫ G.map (L.map (λ_ M.val).hom ≫ A.counit.app M) = _
  calc
    _ = (A.unit.app _ ≫ G.map (L.map (λ_ M.val).hom)) ≫ G.map (A.counit.app M) := by
      rw [Functor.map_comp, Category.assoc]
    _ = ((λ_ M.val).hom ≫ A.unit.app M.val) ≫ G.map (A.counit.app M) :=
      congrArg (fun f => f ≫ G.map (A.counit.app M)) (A.unit.naturality (λ_ M.val).hom).symm
    _ = (λ_ M.val).hom ≫ (A.unit.app M.val ≫ G.map (A.counit.app M)) := Category.assoc _ _ _
    _ = (λ_ M.val).hom ≫ 𝟙 _ := congrArg (fun f => (λ_ M.val).hom ≫ f) (A.right_triangle_components M)
    _ = _ := Category.comp_id _
theorem moduleTensorMap_comp
    {M₁ M₂ M₃ N₁ N₂ N₃ : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃) (g₁ : N₁ ⟶ N₂) (g₂ : N₂ ⟶ N₃) :
    moduleTensorMap f₁ g₁ ≫ moduleTensorMap f₂ g₂ = moduleTensorMap (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  unfold moduleTensorMap
  rw [← Functor.map_comp, tensorHom_comp_tensorHom]
  rfl

@[simp] theorem moduleTensorMap_id
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    moduleTensorMap (𝟙 M) (𝟙 N) = 𝟙 (moduleTensor M N) := by
  unfold moduleTensorMap
  change (PresheafOfModules.sheafification
    (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))).map (𝟙 _ ⊗ₘ 𝟙 _) = _
  rw [id_tensorHom_id]
  exact CategoryTheory.Functor.map_id _ _

end Ladic
