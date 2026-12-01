/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleHomPresheaf

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{max u v}} (M N : SheafOfModules.{max u v} R)

/-- Scalar compatibility is local for the Grothendieck topology. -/
theorem moduleHomSubfunctor_isSheaf :
    Presheaf.IsSheaf J (moduleHomSubfunctor M N).toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type]
  apply (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type J _).mp
    (N.isSheaf.hom M.val.presheaf))).mpr
  intro U α hS V r x
  have hN := (isSheaf_iff_isSheaf_of_type J _).mp
    ((moduleUnderlyingSet R).obj N).property
  apply (hN _ (J.pullback_stable V.hom hS)).isSeparatedFor.ext
  intro W p hp
  let T : Over U.unop := Over.mk (p ≫ V.hom)
  let q : T ⟶ V := Over.homMk p rfl
  have hn (y : M.val.obj (op V.left)) :
      N.val.map p.op (moduleLocalHomApp M N α V y) =
        moduleLocalHomApp M N α T (M.val.map p.op y) :=
    (congrArg (fun f => f y) (α.naturality q.op)).symm
  have hl : ModuleLocalHomLinear M N
      ((presheafHom M.val.presheaf N.val.presheaf).map (p ≫ V.hom).op α) := hp
  have ht (a : R.obj.obj (op W)) (y : M.val.obj (op W)) :
      moduleLocalHomApp M N α T (a • y) = a • moduleLocalHomApp M N α T y := by
    have h := hl (Over.mk (𝟙 W)) a y
    have he : moduleLocalHomApp M N
        ((presheafHom M.val.presheaf N.val.presheaf).map (p ≫ V.hom).op α)
        (Over.mk (𝟙 W)) = moduleLocalHomApp M N α T :=
      congrArg AddCommGrpCat.Hom.hom (presheafHom_map_app_op_mk_id (p ≫ V.hom) α)
    change moduleLocalHomApp M N
        ((presheafHom M.val.presheaf N.val.presheaf).map (p ≫ V.hom).op α)
        (Over.mk (𝟙 W)) (a • y) = a • moduleLocalHomApp M N
        ((presheafHom M.val.presheaf N.val.presheaf).map (p ≫ V.hom).op α)
        (Over.mk (𝟙 W)) y at h
    rwa [he] at h
  change N.val.map p.op (moduleLocalHomApp M N α V (r • x)) =
    N.val.map p.op (r • moduleLocalHomApp M N α V x)
  rw [hn, M.val.map_smul, ht, N.val.map_smul, hn]

/-- The sheaf of module morphisms on slice sites. -/
noncomputable def moduleHomSheaf : Sheaf J (Type (max u v)) :=
  ⟨(moduleHomSubfunctor M N).toFunctor, moduleHomSubfunctor_isSheaf M N⟩

end Ladic
