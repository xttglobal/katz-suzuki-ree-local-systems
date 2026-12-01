/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoveringModule

@[expose] public section

/-! Functoriality of coefficient direct images in the covering object. -/
open CategoryTheory Limits
universe v w w'
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {C : Type w} [Category.{w'} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v}) (U : C)

/-- Precomposition along a morphism of covering objects. -/
noncomputable def coveringPullback {V : C} (f : U ⟶ V) : coveringModule R V ⟶ coveringModule R U where
  val.app W := by
    let M := (coveringModule R V).val.obj W
    let N := (coveringModule R U).val.obj W
    exact @ModuleCat.ofHom (R.obj.obj W) _ M N
      (inferInstanceAs (AddCommGroup M)) M.isModule
      (inferInstanceAs (AddCommGroup N)) N.isModule {
      toFun := fun s => (R.obj.map (prod.map f (𝟙 W.unop)).op).hom s
      map_add' := by intros; simp
      map_smul' := by
        intro r s
        change R.obj.map (prod.map f (𝟙 W.unop)).op
          (R.obj.map (prod.snd : V ⨯ W.unop ⟶ W.unop).op r *
            (show R.obj.obj (Opposite.op (V ⨯ W.unop)) from s)) =
          R.obj.map (prod.snd : U ⨯ W.unop ⟶ W.unop).op r *
            R.obj.map (prod.map f (𝟙 W.unop)).op s
        rw [map_mul]
        congr 1
        change ((R.obj.map (prod.snd : V ⨯ W.unop ⟶ W.unop).op ≫
          R.obj.map (prod.map f (𝟙 W.unop)).op) r) = _
        rw [← R.obj.map_comp, ← op_comp, prod.map_snd, Category.comp_id] }
  val.naturality {W T} g := by
    ext s
    change (R.obj.map (prod.map (𝟙 V) g.unop).op ≫
      R.obj.map (prod.map f (𝟙 T.unop)).op) s =
      (R.obj.map (prod.map f (𝟙 W.unop)).op ≫
        R.obj.map (prod.map (𝟙 U) g.unop).op) s
    simp only [← R.obj.map_comp, ← op_comp, prod.map_map,
      Category.id_comp, Category.comp_id]

@[simp] theorem coveringPullback_id : coveringPullback R U (𝟙 U) = 𝟙 _ := by
  ext W s
  change R.obj.map (prod.map (𝟙 U) (𝟙 W.unop)).op s = s
  simp

@[simp] theorem coveringPullback_comp {V T : C} (f : U ⟶ V) (g : V ⟶ T) :
    coveringPullback R U (f ≫ g) = coveringPullback R V g ≫ coveringPullback R U f := by
  ext W s
  change R.obj.map (prod.map (f ≫ g) (𝟙 W.unop)).op s =
    R.obj.map (prod.map f (𝟙 W.unop)).op (R.obj.map (prod.map g (𝟙 W.unop)).op s)
  rw [prod.map_comp_id, op_comp, R.obj.map_comp]
  rfl

theorem coveringPullback_end (f : U ⟶ U) :
    coveringPullback R U f = coveringMap R U f := rfl

/-- An isomorphism of covering objects acts contravariantly on coefficient sheaves. -/
noncomputable def coveringPullbackIso {V : C} (e : U ≅ V) :
    coveringModule R V ≅ coveringModule R U where
  hom := coveringPullback R U e.hom
  inv := coveringPullback R V e.inv
  hom_inv_id := by rw [← coveringPullback_comp, e.inv_hom_id, coveringPullback_id]
  inv_hom_id := by rw [← coveringPullback_comp, e.hom_inv_id, coveringPullback_id]

end Ladic
