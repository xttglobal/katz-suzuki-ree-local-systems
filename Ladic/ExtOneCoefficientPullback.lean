/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneExactFunctorCoherence

/-! Composition of degree-one Ext pullbacks with specified source and
coefficient comparison maps. These algebraic laws isolate the remaining
geometric coherence equalities. -/

@[expose] public noncomputable section
universe u v w u' v' w' u'' v'' w''
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]

def extOneCoefficientPullback
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z A : C} {Z' A' : D} (j : Z' ⟶ F.obj Z) (c : F.obj A ⟶ A') :
    Ext.{w} Z A 1 →+ Ext.{w'} Z' A' 1 :=
  ((Ext.mk₀ c).postcomp Z' (add_zero 1)).comp
    (((Ext.mk₀ j).precomp (F.obj A) (zero_add 1)).comp (F.mapExtAddHom Z A 1))

theorem extOneCoefficientPullback_apply
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z A : C} {Z' A' : D} (j : Z' ⟶ F.obj Z) (c : F.obj A ⟶ A')
    (x : Ext.{w} Z A 1) :
    extOneCoefficientPullback F j c x =
      ((Ext.mk₀ j).comp (x.mapExactFunctor F) (zero_add 1)).comp
        (Ext.mk₀ c) (add_zero 1) := rfl

variable [EnoughInjectives C]

theorem extOneCoefficientPullback_id {Z A : C} (x : Ext.{w} Z A 1) :
    extOneCoefficientPullback (𝟭 C) (𝟙 Z) (𝟙 A) x = x := by
  simp only [extOneCoefficientPullback_apply, extOne_mapExactFunctor_id,
    Ext.mk₀_id_comp]
  exact Ext.comp_mk₀_id x

theorem extOneCoefficientPullback_comp
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {Z A : C} {Z' A' : D} {Z'' A'' : E}
    (jF : Z' ⟶ F.obj Z) (cF : F.obj A ⟶ A')
    (jG : Z'' ⟶ G.obj Z') (cG : G.obj A' ⟶ A'') (x : Ext.{w} Z A 1) :
    extOneCoefficientPullback G jG cG (extOneCoefficientPullback F jF cF x) =
      extOneCoefficientPullback (F ⋙ G) (jG ≫ G.map jF) (G.map cF ≫ cG) x := by
  simp only [extOneCoefficientPullback_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, extOne_mapExactFunctor_comp,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀_assoc]

/-- Comparing exact functors only requires equality of their source and
coefficient maps. The transformation need not be invertible. -/
theorem extOneCoefficientPullback_naturality
    (F G : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) {Z A : C} {Z' A' : D}
    (jF : Z' ⟶ F.obj Z) (cF : F.obj A ⟶ A')
    (jG : Z' ⟶ G.obj Z) (cG : G.obj A ⟶ A')
    (hj : jF ≫ α.app Z = jG) (hc : α.app A ≫ cG = cF)
    (x : Ext.{w} Z A 1) :
    extOneCoefficientPullback F jF cF x =
      extOneCoefficientPullback G jG cG x := by
  have h := congrArg
    (fun e : Ext.{w'} (F.obj Z) (G.obj A) 1 =>
      ((Ext.mk₀ jF).comp e (zero_add 1)).comp (Ext.mk₀ cG) (add_zero 1))
    (extOne_mapExactFunctor_naturality F G α x)
  simpa only [extOneCoefficientPullback_apply,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀, hj, hc] using h

end Ladic
