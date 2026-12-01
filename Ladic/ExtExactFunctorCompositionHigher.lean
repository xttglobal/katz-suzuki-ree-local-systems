/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtExactFunctorHigherCoherence
import Ladic.ExtOneExactFunctorCoherence

/-! Composition coherence for the original exact-functor map on Ext in
every degree. Each positive-degree class factors through its
injective-cokernel short exact extension. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
universe u v w u' v' w' u'' v'' w''
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem ext_mapExactFunctor_compFunctor (n : ℕ) {X Y : C} (x : Ext.{w} X Y n) :
    (x.mapExactFunctor (F ⋙ G) : Ext.{w''} (G.obj (F.obj X)) (G.obj (F.obj Y)) n) =
      (x.mapExactFunctor F : Ext.{w'} (F.obj X) (F.obj Y) n).mapExactFunctor G := by
  induction n generalizing X Y with
  | zero =>
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
      simp only [Ext.mapExactFunctor_mk₀]
      rfl
  | succ n ih =>
      obtain ⟨y, rfl⟩ := extSucc_exists_injectiveCokernel_lift X Y n x
      let S := injectiveCokernelSequence Y
      let hS := injectiveCokernelSequence_shortExact Y
      let y' : Ext.{w} X S.X₃ n := y
      change ((y'.comp hS.extClass rfl).mapExactFunctor (F ⋙ G) :
          Ext.{w''} (G.obj (F.obj X)) (G.obj (F.obj Y)) (n+1)) =
        ((y'.comp hS.extClass rfl).mapExactFunctor F :
          Ext.{w'} (F.obj X) (F.obj Y) (n+1)).mapExactFunctor G
      simp only [Ext.mapExactFunctor_comp]
      rw [ih, extOne_mapExactFunctor_comp F G]
      rfl

end Ladic
