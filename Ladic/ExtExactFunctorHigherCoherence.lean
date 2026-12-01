/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneInjectivePresentation
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! All-degree exact-functor Ext coherence. Every positive-degree class
factors through the injective-cokernel extension. Yoneda composition and
short-exact naturality then prove the functor transformation law by
induction, without a supplied higher comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian
universe u v w u' v' w'
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]

theorem extSucc_exists_injectiveCokernel_lift (X Y : C) (n : ℕ)
    (e : Ext.{w} X Y (n+1)) :
    ∃ y : Ext.{w} X (cokernel (Injective.ι Y)) n,
      y.comp (injectiveCokernelSequence_shortExact Y).extClass rfl = e := by
  haveI : Injective (injectiveCokernelSequence Y).X₂ := by
    change Injective (Injective.under Y)
    infer_instance
  exact Ext.covariant_sequence_exact₁ X (injectiveCokernelSequence_shortExact Y) e
    (Ext.eq_zero_of_injective _) rfl

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem ext_mapExactFunctor_higher_naturality (α : F ⟶ G) (n : ℕ)
    {X Y : C} (e : Ext.{w} X Y n) :
    (e.mapExactFunctor F : Ext.{w'} (F.obj X) (F.obj Y) n).comp
        (Ext.mk₀ (α.app Y)) (add_zero n) =
      (Ext.mk₀ (α.app X)).comp (e.mapExactFunctor G) (zero_add n) := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    simp only [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    exact congrArg Ext.mk₀ (α.naturality q)
  | succ n ih =>
    obtain ⟨y, rfl⟩ := extSucc_exists_injectiveCokernel_lift X Y n e
    let S := injectiveCokernelSequence Y
    let hS := injectiveCokernelSequence_shortExact Y
    let φ : S.map F ⟶ S.map G := S.mapNatTrans α
    have hn := (hS.map_of_exact F).extClass_naturality (hS.map_of_exact G) φ
    change (hS.map_of_exact F).extClass.comp (Ext.mk₀ (α.app Y)) (add_zero 1) =
      (Ext.mk₀ (α.app S.X₃)).comp (hS.map_of_exact G).extClass (zero_add 1) at hn
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    rw [Ext.comp_assoc_of_third_deg_zero, hn,
      ← Ext.comp_assoc_of_second_deg_zero]
    change ((y.mapExactFunctor F).comp
      (Ext.mk₀ (α.app (cokernel (Injective.ι Y)))) (add_zero n)).comp
        (hS.map_of_exact G).extClass rfl = _
    exact (congrArg
      (fun z : Ext.{w'} (F.obj X) (G.obj (cokernel (Injective.ι Y))) n =>
        z.comp (hS.map_of_exact G).extClass rfl) (ih y)).trans
      (Ext.comp_assoc (Ext.mk₀ (α.app X)) (y.mapExactFunctor G)
        (hS.map_of_exact G).extClass (zero_add n) rfl (by simp only [zero_add]))

theorem ext_connecting_mapExactFunctor (S : ShortComplex C) (hS : S.ShortExact)
    {A : C} (n : ℕ) (x : Ext.{w} A S.X₃ n) :
    ((x.comp hS.extClass rfl).mapExactFunctor F :
      Ext.{w'} (F.obj A) (F.obj S.X₁) (n+1)) =
      (x.mapExactFunctor F).comp (hS.map_of_exact F).extClass rfl := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]

end Ladic
