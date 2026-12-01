/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtExactFunctorHigherCoherence
import Ladic.ExtOneExactFunctorCoherence

/-! The original exact-functor map on Ext respects the identity in every
degree. Positive-degree classes factor through the injective-cokernel
sequence. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Abelian
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]

theorem ext_mapExactFunctor_id (n : ℕ) {X Y : C} (x : Ext.{w} X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing X Y with
  | zero =>
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
      rw [Ext.mapExactFunctor_mk₀]
      rfl
  | succ n ih =>
      obtain ⟨y, rfl⟩ := extSucc_exists_injectiveCokernel_lift X Y n x
      let S := injectiveCokernelSequence Y
      let hS := injectiveCokernelSequence_shortExact Y
      let y' : Ext.{w} X S.X₃ n := y
      change (y'.comp hS.extClass rfl).mapExactFunctor (𝟭 C) =
        y'.comp hS.extClass rfl
      rw [Ext.mapExactFunctor_comp, ih, extOne_mapExactFunctor_id]
      rfl

end Ladic
