/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExactFunctorSourceExtTransport
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-! The ordinary Hom transformation underlying source-Ext transport by
an additive functor. Its degree-zero comparison is the Ext map, proved
from mk-zero composition laws. Higher compatibility with derived Hom
remains a separate theorem. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian Opposite
universe u u' v w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {A : C} {A' : D} (a : A' ⟶ F.obj A)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def exactFunctorCoyonedaTransport :
    preadditiveCoyoneda.obj (op A) ⟶ F ⋙ preadditiveCoyoneda.obj (op A') where
  app Y := AddCommGrpCat.ofHom
    { toFun f := a ≫ F.map f
      map_zero' := by rw [Functor.map_zero, comp_zero]
      map_add' f g := by rw [F.map_add, Preadditive.comp_add] }
  naturality {Y Z} g := by
    ext f
    change a ≫ F.map (f ≫ g) = (a ≫ F.map f) ≫ F.map g
    rw [F.map_comp, Category.assoc]

theorem exactFunctorCoyonedaTransport_apply (Y : C) (f : A ⟶ Y) :
    (exactFunctorCoyonedaTransport F a).app Y f = a ≫ F.map f := rfl

variable [HasExt.{w} C] [HasExt.{w'} D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem exactFunctorCoyonedaTransport_mk_zero (Y : C) (f : A ⟶ Y) :
    exactFunctorSourceExtTransport F a Y 0 (Ext.mk₀ f) =
      (Ext.mk₀ ((exactFunctorCoyonedaTransport F a).app Y f) :
        Ext.{w'} A' (F.obj Y) 0) := by
  change (Ext.mk₀ a).comp ((Ext.mk₀ f).mapExactFunctor F) (zero_add 0) = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  rfl

end Ladic
