/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleSliceFiniteProducts
public import Ladic.CoveringModule

@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic.FiniteCover
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type w} [Group G]
  (a : G →* Aut U) (R : Sheaf (ProEt.topology X) RingCat.{v})

def sliceDeckObject (V : Over U) (g : G) : Over U := Over.mk (V.hom ≫ (a g).hom)

noncomputable def sliceDeckGraph (V : Over U) (g : G) :
    sliceDeckObject a V g ⟶ (Over.star U).obj V.left :=
  Over.homMk (localDeckGraph a V.hom g) (by simp [localDeckGraph, sliceDeckObject])

noncomputable def sliceDeckCofan (V : Over U) : Cofan (sliceDeckObject a V) :=
  Cofan.mk ((Over.star U).obj V.left) (sliceDeckGraph a V)

theorem sliceDeckGraph_naturality {V W : Over U} (f : V ⟶ W) (g : G) :
    sliceDeckGraph a V g ≫ (Over.star U).map f.left =
      (Over.map (a g).hom).map f ≫ sliceDeckGraph a W g := by
  apply Over.OverMorphism.ext
  change localDeckGraph a V.hom g ≫ prod.map (𝟙 U) f.left =
    f.left ≫ localDeckGraph a W.hom g
  apply prod.hom_ext
  · simp only [localDeckGraph, Category.assoc, prod.map_fst, prod.lift_fst,
      Category.comp_id]
    rw [← Category.assoc, Over.w f]
  · simp only [localDeckGraph, Category.assoc, prod.map_snd, prod.lift_snd,
      prod.lift_snd_assoc, Category.comp_id, Category.id_comp]

noncomputable def sliceDeckCofanUnderlyingIsColimit [Finite G]
    [IsIso (proetaleDeckMap a)] (V : Over U) :
    IsColimit (Cofan.mk (sliceDeckCofan a V).pt.left.left
      (fun g => ((sliceDeckCofan a V).inj g).left.left)) :=
  localDeckCofanIsColimit a V.hom

/-- Restrict a direct-image section to a local deck sheet. The target is
the exact restriction functor associated to that deck automorphism. -/
noncomputable def torsorDirectImageSheet (g : G) (M : SheafOfModules.{v} (R.over U)) :
    ((SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U)).obj M).over U ⟶
      (SheafOfModules.overMap R (a g).hom).obj M where
  val.app W := ModuleCat.ofHom
    (X := (((SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U)).obj M).over U).val.obj W)
    (Y := ((SheafOfModules.overMap R (a g).hom).obj M).val.obj W) {
      toFun := fun m => M.val.map (sliceDeckGraph a W.unop g).op m
      map_add' := by intro m n; exact map_add _ _ _
      map_smul' := by
        intro r m
        change M.val.map (sliceDeckGraph a W.unop g).op
          ((R.obj.map (prod.snd : U ⨯ W.unop.left ⟶ W.unop.left).op r) •
            (show M.val.obj (op ((Over.star U).obj W.unop.left)) from m)) =
            r • M.val.map (sliceDeckGraph a W.unop g).op m
        rw [M.val.map_smul]
        congr 1
        change (R.obj.map (prod.snd : U ⨯ W.unop.left ⟶ W.unop.left).op ≫
          R.obj.map (localDeckGraph a W.unop.hom g).op) r = r
        rw [← R.obj.map_comp, ← op_comp]
        simp [localDeckGraph] }
  val.naturality {W Z} f := by
    ext m
    let m' : M.val.obj (op ((Over.star U).obj W.unop.left)) := m
    change M.val.map (sliceDeckGraph a Z.unop g).op
      (M.val.map ((Over.star U).map f.unop.left).op m') =
        M.val.map ((Over.map (a g).hom).map f.unop).op
          (M.val.map (sliceDeckGraph a W.unop g).op m')
    have hm := congrArg (fun k : sliceDeckObject a Z.unop g ⟶ (Over.star U).obj W.unop.left =>
      (M.val.map k.op m' : M.val.obj (op (sliceDeckObject a Z.unop g))))
      (sliceDeckGraph_naturality a f.unop g)
    simp only [op_comp, M.val.map_comp_apply] at hm
    exact hm

theorem torsorDirectImageSheet_naturality (g : G)
    {M N : SheafOfModules.{v} (R.over U)} (f : M ⟶ N) :
    ((SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U)).map f).over U ≫
      torsorDirectImageSheet a R g N =
    torsorDirectImageSheet a R g M ≫ (SheafOfModules.overMap R (a g).hom).map f := by
  ext W m
  exact (PresheafOfModules.naturality_apply f.val (sliceDeckGraph a W.unop g).op m).symm

end Ladic.FiniteCover
