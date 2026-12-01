/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExactFunctorExtensionPresentation
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! Coherence of the exact-functor map on degree-one Ext.
Injective-cokernel presentations reduce each law to short exact
sequences and their morphisms, without choosing a new Ext functor. -/

@[expose] public noncomputable section
universe u v w u' v' w' u'' v'' w''
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]

theorem extOne_mapExactFunctor_id {X Y : C} (e : Ext.{w} X Y 1) :
    e.mapExactFunctor (𝟭 C) = e := by
  obtain ⟨q, rfl⟩ := extOne_exists_injectiveCokernel_lift X Y e
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass] <;> rfl

theorem extOne_mapExactFunctor_comp
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X Y : C} (e : Ext.{w} X Y 1) :
    (e.mapExactFunctor (F ⋙ G) : Ext.{w''} (G.obj (F.obj X)) (G.obj (F.obj Y)) 1) =
      (e.mapExactFunctor F : Ext.{w'} (F.obj X) (F.obj Y) 1).mapExactFunctor G := by
  obtain ⟨q, rfl⟩ := extOne_exists_injectiveCokernel_lift X Y e
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass] <;> rfl

/-- A natural transformation of exact functors induces the Ext1
naturality square, even when it is not invertible. -/
theorem extOne_mapExactFunctor_naturality
    (F G : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) {X Y : C} (e : Ext.{w} X Y 1) :
    (e.mapExactFunctor F : Ext.{w'} (F.obj X) (F.obj Y) 1).comp
        (Ext.mk₀ (α.app Y)) (add_zero 1) =
      (Ext.mk₀ (α.app X)).comp (e.mapExactFunctor G) (zero_add 1) := by
  obtain ⟨q, rfl⟩ := extOne_exists_injectiveCokernel_lift X Y e
  let S := injectiveCokernelSequence Y
  let hS := injectiveCokernelSequence_shortExact Y
  let d : S.map F ⟶ S.map G := S.mapNatTrans α
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  calc
    _ = (Ext.mk₀ (F.map q ≫ α.app S.X₃)).comp
        (hS.map_of_exact G).extClass (zero_add 1) :=
      by
        have hn : (hS.map_of_exact F).extClass.comp (Ext.mk₀ (α.app Y)) (add_zero 1) =
            (Ext.mk₀ (α.app S.X₃)).comp (hS.map_of_exact G).extClass (zero_add 1) :=
          (hS.map_of_exact F).extClass_naturality (hS.map_of_exact G) d
        exact (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (F.map q))
          (hS.map_of_exact F).extClass (Ext.mk₀ (α.app Y)) (zero_add 1)).trans
          ((congrArg (fun b : Ext.{w'} (F.obj S.X₃) (G.obj Y) 1 =>
            (Ext.mk₀ (F.map q)).comp b (zero_add 1)) hn).trans
            (Ext.mk₀_comp_mk₀_assoc (F.map q) (α.app S.X₃) (hS.map_of_exact G).extClass))
    _ = (Ext.mk₀ (α.app X ≫ G.map q)).comp
        (hS.map_of_exact G).extClass (zero_add 1) :=
      congrArg (fun k : F.obj X ⟶ G.obj S.X₃ =>
        (Ext.mk₀ k).comp (hS.map_of_exact G).extClass (zero_add 1)) (α.naturality q)
    _ = _ := (Ext.mk₀_comp_mk₀_assoc (α.app X) (G.map q) (hS.map_of_exact G).extClass).symm

end Ladic
