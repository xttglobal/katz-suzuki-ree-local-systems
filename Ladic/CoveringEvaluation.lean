/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoveringModule

@[expose] public section

open CategoryTheory Limits Opposite
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w}) (U : C)
set_option backward.isDefEq.respectTransparency false

noncomputable def coveringEvaluation :
    (coveringModule R U).over U ⟶ SheafOfModules.unit (R.over U) where
  val.app V := by
    let M := ((coveringModule R U).over U).val.obj V
    let N := (SheafOfModules.unit (R.over U)).val.obj V
    letI : Module (R.obj.obj (op V.unop.left)) M := M.isModule
    letI : Module (R.obj.obj (op V.unop.left)) N := N.isModule
    exact @ModuleCat.ofHom _ _ M N _ M.isModule _ N.isModule {
      toFun := fun s => R.obj.map (prod.lift V.unop.hom (𝟙 V.unop.left)).op s
      map_add' := by intros; simp
      map_smul' := by
        intro r s
        change R.obj.map (prod.lift V.unop.hom (𝟙 V.unop.left)).op
          (R.obj.map (prod.snd : U ⨯ V.unop.left ⟶ V.unop.left).op (show R.obj.obj (op V.unop.left) from r) *
            (show R.obj.obj (op (U ⨯ V.unop.left)) from s)) =
            (show R.obj.obj (op V.unop.left) from r) * R.obj.map (prod.lift V.unop.hom (𝟙 V.unop.left)).op s
        rw [map_mul]
        congr 1
        change ((R.obj.map (prod.snd : U ⨯ V.unop.left ⟶ V.unop.left).op ≫
          R.obj.map (prod.lift V.unop.hom (𝟙 V.unop.left)).op) r) = r
        rw [← R.obj.map_comp, ← op_comp, prod.lift_snd]
        simp }
  val.naturality {V W} f := by
    ext s
    change R.obj.map (prod.lift W.unop.hom (𝟙 W.unop.left)).op
      (R.obj.map (prod.map (𝟙 U) f.unop.left).op s) =
      R.obj.map f.unop.left.op
        (R.obj.map (prod.lift V.unop.hom (𝟙 V.unop.left)).op s)
    simp only [← Functor.map_comp_apply, ← op_comp]
    apply congrArg (fun k : W.unop.left ⟶ U ⨯ V.unop.left => R.obj.map k.op s)
    apply prod.hom_ext
    · simp only [Category.assoc, prod.map_fst, prod.lift_fst, Category.comp_id]
      exact f.unop.w.symm
    · simp only [Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc, Category.id_comp, Category.comp_id]

end Ladic
