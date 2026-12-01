/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleHomSheaf

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{max u v}} (N : SheafOfModules.{max u v} R)

/-- Sections on the slice are exactly sections over its terminal object. -/
noncomputable def moduleOverSectionsEquiv (U : C) :
    (N.over U).sections ≃ N.val.obj (op U) where
  toFun s := s.val (op (Over.mk (𝟙 U)))
  invFun x := PresheafOfModules.sectionsMk
    (fun V => N.val.map V.unop.hom.op x) (by
      intro V W f
      change N.val.map f.unop.left.op (N.val.map V.unop.hom.op x) =
        N.val.map W.unop.hom.op x
      rw [← N.val.map_comp_apply]
      change N.val.map (f.unop.left ≫ V.unop.hom).op x = _
      rw [f.unop.w])
  left_inv s := by
    apply PresheafOfModules.sections_ext
    intro V
    exact s.property (Over.homMk V.unop.hom (by simp) :
      V.unop ⟶ Over.mk (𝟙 U)).op
  right_inv x := by
    change N.val.map (𝟙 U).op x = x
    simp

/-- A local module map from the unit is determined by the image of one. -/
noncomputable def moduleUnitHomSectionEquiv (U : C) :
    (moduleHomSheaf (SheafOfModules.unit R) N).obj.obj (op U) ≃ N.val.obj (op U) :=
  (moduleHomSectionEquiv (SheafOfModules.unit R) N U).trans
    ((N.over U).unitHomEquiv.trans (moduleOverSectionsEquiv N U))

/-- Internal Hom from the unit module is the underlying set sheaf. -/
noncomputable def moduleUnitHomSheafIso :
    moduleHomSheaf (SheafOfModules.unit R) N ≅ (moduleUnderlyingSet R).obj N := by
  refine ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U => (moduleUnitHomSectionEquiv N U.unop).toIso) ?_)
  intro U V f
  ext α
  change moduleLocalHomApp (SheafOfModules.unit R) N
      ((presheafHom (SheafOfModules.unit R).val.presheaf N.val.presheaf).map f α.val)
      (Over.mk (𝟙 V.unop)) (1 : R.obj.obj V) =
    N.val.map f (moduleLocalHomApp (SheafOfModules.unit R) N α.val
      (Over.mk (𝟙 U.unop)) (1 : R.obj.obj U))
  have he := congrArg AddCommGrpCat.Hom.hom
    (presheafHom_map_app_op_mk_id f.unop α.val)
  change moduleLocalHomApp (SheafOfModules.unit R) N
      ((presheafHom (SheafOfModules.unit R).val.presheaf N.val.presheaf).map f α.val)
      (Over.mk (𝟙 V.unop)) =
    moduleLocalHomApp (SheafOfModules.unit R) N α.val (Over.mk f.unop) at he
  rw [he]
  have h := congrArg (fun g => g (1 : R.obj.obj U))
    (α.val.naturality (Over.homMk f.unop (by simp) :
      Over.mk f.unop ⟶ Over.mk (𝟙 U.unop)).op)
  change moduleLocalHomApp (SheafOfModules.unit R) N α.val (Over.mk f.unop)
      ((R.obj.map f).hom (1 : R.obj.obj U)) =
    N.val.map f (moduleLocalHomApp (SheafOfModules.unit R) N α.val
      (Over.mk (𝟙 U.unop)) (1 : R.obj.obj U)) at h
  rw [map_one] at h
  exact h

end Ladic
