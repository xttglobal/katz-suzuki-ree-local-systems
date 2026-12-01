/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensorSections
public import Ladic.ModuleTensorRestriction

@[expose] public section

/-! Tensor generators and restriction, proved on sections. -/
open CategoryTheory MonoidalCategory
universe u v w
set_option backward.isDefEq.respectTransparency true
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

omit [∀ (F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}),
  (Over.forget U).op.HasPointwiseRightKanExtension F] in
 theorem moduleSheafificationRestrictionMap_adjunct
    (S : Sheaf J RingCat.{u}) (P : PresheafOfModules.{u} S.obj) :
    PresheafOfModules.sheafificationHomEquiv
      (R := S.over U)
      (P := (PresheafOfModules.pushforward₀ (Over.forget U) S.obj).obj P)
      (F := ((PresheafOfModules.sheafification (R := S) (𝟙 S.obj)).obj P).over U)
      (𝟙 (S.over U).obj) (moduleSheafificationRestrictionMap S U P) =
    (PresheafOfModules.pushforward₀ (Over.forget U) S.obj).map
      ((PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)).unit.app P) :=
  Equiv.apply_symm_apply _ _

theorem moduleTensorRestrictionIso_inv_unit_apply
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩)
    (W : (Over U)ᵒᵖ) (z : (M.val ⊗ N.val).obj ((Over.forget U).op.obj W)) :
    (moduleTensorRestrictionIso (R := R) U M N).inv.val.app W
        ((moduleTensorUnit (R := (Over.forget U).op ⋙ R) (M.over U) (N.over U)).app W z) =
      (moduleTensorUnit (R := R) M N).app ((Over.forget U).op.obj W) z := by
  have h := moduleSheafificationRestrictionMap_adjunct U
    (⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩ : Sheaf J RingCat) (M.val ⊗ N.val)
  exact ConcreteCategory.congr_hom (congrArg (fun k => k.app W) h) z

theorem moduleTensorRestrictionIso_inv_unit
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    moduleTensorUnit (R := (Over.forget U).op ⋙ R) (M.over U) (N.over U) ≫
        (moduleTensorRestrictionIso U M N).inv.val =
      (PresheafOfModules.pushforward₀ (Over.forget U) (R ⋙ forget₂ _ _)).map
        (moduleTensorUnit M N) := by
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact moduleTensorRestrictionIso_inv_unit_apply (R := R) U M N W z

theorem moduleTensorRestrictionIso_hom_unit_apply
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩)
    (W : (Over U)ᵒᵖ) (z : (M.val ⊗ N.val).obj ((Over.forget U).op.obj W)) :
    (moduleTensorRestrictionIso (R := R) U M N).hom.val.app W
        ((moduleTensorUnit (R := R) M N).app ((Over.forget U).op.obj W) z) =
      (moduleTensorUnit (R := (Over.forget U).op ⋙ R) (M.over U) (N.over U)).app W z := by
  have h := moduleTensorRestrictionIso_inv_unit_apply (R := R) U M N W z
  have hi := congrArg (fun k => k.val.app W)
    (moduleTensorRestrictionIso (R := R) U M N).inv_hom_id
  calc
    _ = (moduleTensorRestrictionIso (R := R) U M N).hom.val.app W
        ((moduleTensorRestrictionIso (R := R) U M N).inv.val.app W
          ((moduleTensorUnit (R := (Over.forget U).op ⋙ R)
            (M.over U) (N.over U)).app W z)) :=
      congrArg ((moduleTensorRestrictionIso (R := R) U M N).hom.val.app W) h.symm
    _ = _ := ConcreteCategory.congr_hom hi _

theorem moduleTensorRestrictionIso_hom_unit
    (M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    (PresheafOfModules.pushforward₀ (Over.forget U) (R ⋙ forget₂ _ _)).map
        (moduleTensorUnit M N) ≫ (moduleTensorRestrictionIso U M N).hom.val =
      moduleTensorUnit (R := (Over.forget U).op ⋙ R) (M.over U) (N.over U) := by
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact moduleTensorRestrictionIso_hom_unit_apply (R := R) U M N W z

/-- The sectionwise tensor still generates after restriction to an object. -/
theorem moduleTensor_over_hom_ext
    {M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    {P : SheafOfModules.{u} (Sheaf.over (⟨R ⋙ forget₂ _ _, hR⟩ : Sheaf J RingCat) U)}
    {f g : (moduleTensor M N).over U ⟶ P}
    (h : (PresheafOfModules.pushforward₀ (Over.forget U) (R ⋙ forget₂ _ _)).map
        (moduleTensorUnit M N) ≫ f.val =
      (PresheafOfModules.pushforward₀ (Over.forget U) (R ⋙ forget₂ _ _)).map
        (moduleTensorUnit M N) ≫ g.val) : f = g := by
  apply (cancel_epi (moduleTensorRestrictionIso (R := R) U M N).inv).mp
  apply moduleTensor_hom_ext (R := (Over.forget U).op ⋙ R)
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hh := ConcreteCategory.congr_hom (congrArg (fun k => k.app W) h) z
  change f.val.app W ((moduleTensorRestrictionIso (R := R) U M N).inv.val.app W
    ((moduleTensorUnit (R := (Over.forget U).op ⋙ R) (M.over U) (N.over U)).app W z)) =
    g.val.app W ((moduleTensorRestrictionIso (R := R) U M N).inv.val.app W
    ((moduleTensorUnit (R := (Over.forget U).op ⋙ R) (M.over U) (N.over U)).app W z))
  rw [moduleTensorRestrictionIso_inv_unit_apply (R := R) U M N W z]
  exact hh

noncomputable local instance : MonoidalCategory (PresheafOfModules.{u}
    (Sheaf.over (⟨R ⋙ forget₂ _ _, hR⟩ : Sheaf J RingCat) U).obj) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModules.{u}
    (((Over.forget U).op ⋙ R) ⋙ forget₂ CommRingCat RingCat)))

theorem moduleTensorLocalTrivialization_unit_apply
    {M N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (f : M.over U ≅ SheafOfModules.unit _) (g : N.over U ≅ SheafOfModules.unit _)
    (W : (Over U)ᵒᵖ) (z : (M.val ⊗ N.val).obj ((Over.forget U).op.obj W)) :
    (moduleTensorLocalTrivialization U f g).hom.val.app W
      ((moduleTensorUnit (R := R) M N).app ((Over.forget U).op.obj W) z) =
      (λ_ (SheafOfModules.unit (Sheaf.over
        (⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩ : Sheaf J RingCat) U)).val).hom.app W
        ((f.hom.val ⊗ₘ g.hom.val).app W z) := by
  let L : SheafOfModules.{u} (Sheaf.over
      (⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩ : Sheaf J RingCat) U) :=
    SheafOfModules.unit _
  have hn := ConcreteCategory.congr_hom (congrArg (fun k => k.app W)
    (moduleTensorUnit_naturality (R := (Over.forget U).op ⋙ R) f.hom g.hom)) z
  have hl := congrArg (fun k => k.app W)
    (moduleTensorUnit_leftUnit (R := (Over.forget U).op ⋙ R) L)
  change (moduleTensorLeftUnit (R := (Over.forget U).op ⋙ R) L).hom.val.app W
    ((moduleTensorMap (R := (Over.forget U).op ⋙ R) f.hom g.hom).val.app W
      ((moduleTensorRestrictionIso (R := R) U M N).hom.val.app W
        ((moduleTensorUnit (R := R) M N).app ((Over.forget U).op.obj W) z))) = _
  rw [moduleTensorRestrictionIso_hom_unit_apply (R := R) U M N W z]
  exact (congrArg ((moduleTensorLeftUnit (R := (Over.forget U).op ⋙ R)
    L).hom.val.app W) hn).trans
      (ConcreteCategory.congr_hom hl _)
end Ladic
