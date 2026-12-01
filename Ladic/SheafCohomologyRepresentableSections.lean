/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.Algebra.Category.Grp.Adjunctions

/-! Degree-zero cohomology of a site object is its group of sections. The
source is Mathlib's free abelian sheaf on the represented presheaf,
exactly the source of `Sheaf.H'`, not a replacement cohomology. -/

@[expose] public noncomputable section
universe w v u
namespace Ladic
open CategoryTheory CategoryTheory.Abelian Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]

abbrev freeAbelianRepresentableSheaf (U : C) : Sheaf J AddCommGrpCat.{v} :=
  (presheafToSheaf J AddCommGrpCat).obj ((yoneda.obj U) ⋙ AddCommGrpCat.free)

abbrev freeAbelianRepresentableFunctor : C ⥤ Sheaf J AddCommGrpCat.{v} :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf J AddCommGrpCat

def freeAbelianRepresentableHomEquiv (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    (freeAbelianRepresentableSheaf J U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction J AddCommGrpCat).homEquiv _ F).trans
    (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv (yoneda.obj U) F.obj).trans
      yonedaEquiv)

theorem freeAbelianRepresentableHomEquiv_apply (U : C)
    (F : Sheaf J AddCommGrpCat.{v}) (f : freeAbelianRepresentableSheaf J U ⟶ F) :
    freeAbelianRepresentableHomEquiv J U F f =
      f.hom.app (op U)
        ((toSheafify J ((yoneda.obj U) ⋙ AddCommGrpCat.free)).app (op U)
          (FreeAbelianGroup.of (𝟙 U))) := rfl

def freeAbelianRepresentableHomAddEquiv (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    (freeAbelianRepresentableSheaf J U ⟶ F) ≃+ F.obj.obj (op U) where
  __ := freeAbelianRepresentableHomEquiv J U F
  map_add' f g := rfl

theorem freeAbelianRepresentableHomAddEquiv_naturality
    (U : C) {F G : Sheaf J AddCommGrpCat.{v}} (g : F ⟶ G)
    (f : freeAbelianRepresentableSheaf J U ⟶ F) :
    freeAbelianRepresentableHomAddEquiv J U G (f ≫ g) =
      g.hom.app (op U) (freeAbelianRepresentableHomAddEquiv J U F f) := rfl

theorem freeAbelianRepresentableHomAddEquiv_restrict
    {U V : C} (i : U ⟶ V) (F : Sheaf J AddCommGrpCat.{v})
    (f : freeAbelianRepresentableSheaf J V ⟶ F) :
    freeAbelianRepresentableHomAddEquiv J U F
        ((freeAbelianRepresentableFunctor J).map i ≫ f) =
      F.obj.map i.op (freeAbelianRepresentableHomAddEquiv J V F f) := by
  change yonedaEquiv
      (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv (yoneda.obj U) F.obj)
        (((sheafificationAdjunction J AddCommGrpCat).homEquiv _ F)
          ((presheafToSheaf J AddCommGrpCat).map
            ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free |>.map (yoneda.map i)) ≫ f))) = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ i).symm

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- Evaluation of the degree-zero Ext class on the identity generator. -/
def sheafCohomologyRepresentableZeroEquiv (F : Sheaf J AddCommGrpCat.{v}) (U : C) :
    F.H' 0 U ≃+ F.obj.obj (op U) :=
  Ext.addEquiv₀.trans (freeAbelianRepresentableHomAddEquiv J U F)

theorem sheafCohomologyRepresentableZeroEquiv_mk₀
    (F : Sheaf J AddCommGrpCat.{v}) (U : C)
    (f : freeAbelianRepresentableSheaf J U ⟶ F) :
    sheafCohomologyRepresentableZeroEquiv J F U (Ext.mk₀ f) =
      freeAbelianRepresentableHomAddEquiv J U F f :=
  congrArg (freeAbelianRepresentableHomAddEquiv J U F) (Ext.addEquiv₀.apply_symm_apply f)

theorem sheafCohomologyRepresentableZeroEquiv_restrict
    (F : Sheaf J AddCommGrpCat.{v}) {U V : C} (i : U ⟶ V) (x : F.H' 0 V) :
    sheafCohomologyRepresentableZeroEquiv J F U ((F.cohomologyPresheaf 0).map i.op x) =
      F.obj.map i.op (sheafCohomologyRepresentableZeroEquiv J F V x) := by
  obtain ⟨a, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  change freeAbelianRepresentableSheaf J V ⟶ F at a
  change sheafCohomologyRepresentableZeroEquiv J F U
      ((Ext.mk₀ ((freeAbelianRepresentableFunctor J).map i)).comp (Ext.mk₀ a) (zero_add 0)) =
    F.obj.map i.op (sheafCohomologyRepresentableZeroEquiv J F V (Ext.mk₀ a))
  rw [Ext.mk₀_comp_mk₀, sheafCohomologyRepresentableZeroEquiv_mk₀,
    sheafCohomologyRepresentableZeroEquiv_mk₀]
  exact freeAbelianRepresentableHomAddEquiv_restrict J i F a

end Ladic
