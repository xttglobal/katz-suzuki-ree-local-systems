/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExactFunctorSourceExtTransport
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-! The Yoneda boundary is fixed whenever its forward short-complex map
agrees with source transport on the boundary input. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian
universe w
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
  (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem exactFunctorSourceExtTransport_fixedBoundary_connecting
    {A : C} (a : A ⟶ F.obj A) (S : ShortComplex C) (hS : S.ShortExact)
    (φ : S ⟶ S.map F) (n : ℕ) (x : Ext.{w} A S.X₃ n)
    (h3 : exactFunctorSourceExtTransport F a S.X₃ n x =
      x.comp (Ext.mk₀ φ.τ₃) (add_zero n)) :
    exactFunctorSourceExtTransport F a S.X₁ (n+1) (x.comp hS.extClass rfl) =
      (x.comp hS.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero (n+1)) := by
  let eT : Ext.{w} (F.obj S.X₃) (F.obj S.X₁) 1 := (hS.map_of_exact F).extClass
  have he : hS.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1) =
      (Ext.mk₀ φ.τ₃).comp eT (zero_add 1) :=
    hS.extClass_naturality (hS.map_of_exact F) φ
  calc
    _ = (exactFunctorSourceExtTransport F a S.X₃ n x).comp eT rfl :=
      exactFunctorSourceExtTransport_connecting F a S hS n x
    _ = (x.comp (Ext.mk₀ φ.τ₃) (add_zero n)).comp eT rfl :=
      congrArg (fun q : Ext.{w} A (F.obj S.X₃) n => q.comp eT rfl) h3
    _ = x.comp ((Ext.mk₀ φ.τ₃).comp eT (zero_add 1)) rfl :=
      Ext.comp_assoc_of_second_deg_zero x (Ext.mk₀ φ.τ₃) eT rfl
    _ = x.comp (hS.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1)) rfl :=
      congrArg (fun q : Ext.{w} S.X₃ (F.obj S.X₁) 1 => x.comp q rfl) he.symm
    _ = _ := (Ext.comp_assoc_of_third_deg_zero x hS.extClass (Ext.mk₀ φ.τ₁) rfl).symm

end Ladic
