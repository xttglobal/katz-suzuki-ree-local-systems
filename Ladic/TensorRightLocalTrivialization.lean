/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensorRestrictionSections

@[expose] public section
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

theorem moduleTensorUnit_rightUnit
    (M : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩) :
    moduleTensorUnit M (SheafOfModules.unit _) ≫ (moduleTensorRightUnit M).hom.val =
      (ρ_ M.val).hom := by
  let L := PresheafOfModules.sheafification
    (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))
  let G := SheafOfModules.forget ⟨R ⋙ forget₂ _ _, hR⟩ ⋙
    PresheafOfModules.restrictScalars (𝟙 (R ⋙ forget₂ _ _))
  let A := PresheafOfModules.sheafificationAdjunction
    (R := ⟨R ⋙ forget₂ _ _, hR⟩) (𝟙 (R ⋙ forget₂ _ _))
  change A.unit.app _ ≫ G.map (L.map (ρ_ M.val).hom ≫ A.counit.app M) = _
  calc
    _ = (A.unit.app _ ≫ G.map (L.map (ρ_ M.val).hom)) ≫ G.map (A.counit.app M) := by
      rw [Functor.map_comp, Category.assoc]
    _ = ((ρ_ M.val).hom ≫ A.unit.app M.val) ≫ G.map (A.counit.app M) :=
      congrArg (fun f => f ≫ G.map (A.counit.app M)) (A.unit.naturality (ρ_ M.val).hom).symm
    _ = (ρ_ M.val).hom ≫ (A.unit.app M.val ≫ G.map (A.counit.app M)) := Category.assoc _ _ _
    _ = (ρ_ M.val).hom ≫ 𝟙 _ := congrArg (fun f => (ρ_ M.val).hom ≫ f) (A.right_triangle_components M)
    _ = _ := Category.comp_id _

variable (V : C)
  [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
  [∀ (F : (Over V)ᵒᵖ ⥤ AddCommGrpCat.{u}),
    (Over.forget V).op.HasPointwiseRightKanExtension F]

noncomputable local instance tensorRightLocalSliceMonoidal : MonoidalCategory (PresheafOfModules.{u}
    (Sheaf.over (⟨R ⋙ forget₂ _ _, hR⟩ : Sheaf J RingCat) V).obj) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModules.{u}
    (((Over.forget V).op ⋙ R) ⋙ forget₂ CommRingCat RingCat)))

noncomputable def tensorRightLocalIso
    (M : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩)
    {N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (e : N.over V ≅ SheafOfModules.unit _) :
    (moduleTensor M N).over V ≅ M.over V :=
  moduleTensorRestrictionIso V M N ≪≫
    moduleTensorIso (R := (Over.forget V).op ⋙ R) (Iso.refl _) e ≪≫
    moduleTensorRightUnit (R := (Over.forget V).op ⋙ R) (M.over V)

theorem tensorRightLocalIso_tmul
    (M : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩)
    {N : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (e : N.over V ≅ SheafOfModules.unit _) (W : (Over V)ᵒᵖ)
    (m : M.val.obj ((Over.forget V).op.obj W))
    (n : N.val.obj ((Over.forget V).op.obj W)) :
    (tensorRightLocalIso (R := R) V M e).hom.val.app W
      ((moduleTensorUnit M N).app ((Over.forget V).op.obj W)
        (m ⊗ₜ[R.obj ((Over.forget V).op.obj W)] n)) =
      e.hom.val.app W n • m := by
  let z := m ⊗ₜ[R.obj ((Over.forget V).op.obj W)] n
  have hn := ConcreteCategory.congr_hom
    (C := ModuleCat (R.obj ((Over.forget V).op.obj W))) (congrArg (fun k => k.app W)
    (moduleTensorUnit_naturality (R := (Over.forget V).op ⋙ R)
      (𝟙 (M.over V)) e.hom)) z
  have hr := congrArg (fun k => k.app W)
    (moduleTensorUnit_rightUnit (R := (Over.forget V).op ⋙ R) (M.over V))
  change (moduleTensorRightUnit (R := (Over.forget V).op ⋙ R) (M.over V)).hom.val.app W
    ((moduleTensorMap (R := (Over.forget V).op ⋙ R) (𝟙 _) e.hom).val.app W
      ((moduleTensorRestrictionIso (R := R) V M N).hom.val.app W
        ((moduleTensorUnit (R := R) M N).app ((Over.forget V).op.obj W) z))) = _
  rw [moduleTensorRestrictionIso_hom_unit_apply (R := R) V M N W z]
  exact (congrArg ((moduleTensorRightUnit (R := (Over.forget V).op ⋙ R)
    (M.over V)).hom.val.app W) hn).trans
      (ConcreteCategory.congr_hom
        (C := ModuleCat (R.obj ((Over.forget V).op.obj W))) hr _)

end Ladic
