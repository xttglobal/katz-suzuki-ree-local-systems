/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! Ext transport by an exact functor and a source-object map retains
Yoneda connecting composition. For an equivalence and source isomorphism
its inverse is constructed, not postulated. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian
universe w w'
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
set_option backward.defeqAttrib.useBackward true

def exactFunctorSourceExtTransport {A : C} {A' : D} (u : A' ⟶ F.obj A)
    (Y : C) (n : ℕ) : Ext.{w} A Y n →+ Ext.{w'} A' (F.obj Y) n :=
  ((Ext.mk₀ u).precomp (F.obj Y) (zero_add n)).comp (F.mapExtAddHom A Y n)

theorem exactFunctorSourceExtTransport_connecting {A : C} {A' : D}
    (u : A' ⟶ F.obj A) (S : ShortComplex C) (hS : S.ShortExact)
    (n : ℕ) (x : Ext.{w} A S.X₃ n) :
    exactFunctorSourceExtTransport F u S.X₁ (n+1) (x.comp hS.extClass rfl) =
      (exactFunctorSourceExtTransport F u S.X₃ n x).comp
        (hS.map_of_exact F).extClass rfl := by
  change (Ext.mk₀ u).comp ((x.comp hS.extClass rfl).mapExactFunctor F)
      (zero_add (n+1)) =
    ((Ext.mk₀ u).comp (x.mapExactFunctor F) (zero_add n)).comp
      (hS.map_of_exact F).extClass rfl
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc (Ext.mk₀ u) (x.mapExactFunctor F)
    (hS.map_of_exact F).extClass (zero_add n) rfl (by simp only [zero_add])).symm

def sourceIsoExtAddEquiv {U V : D} (e : U ≅ V) (Y : D) (n : ℕ) :
    Ext.{w'} V Y n ≃+ Ext.{w'} U Y n where
  toFun x := (Ext.mk₀ e.hom).comp x (zero_add n)
  invFun x := (Ext.mk₀ e.inv).comp x (zero_add n)
  left_inv x := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add n))
      (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  right_inv x := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add n))
      (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  map_add' x y := Ext.comp_add _ _ _ _

def exactEquivalenceSourceExtAddEquiv [EnoughInjectives C] [F.IsEquivalence]
    {A : C} {A' : D} (e : A' ≅ F.obj A) (Y : C) (n : ℕ) :
    Ext.{w} A Y n ≃+ Ext.{w'} A' (F.obj Y) n := by
  letI : F.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_isEquivalence
  exact (AddEquiv.ofBijective (F.mapExtAddHom A Y n)
    (F.mapExt_bijective_of_preservesInjectiveObjects A Y n)).trans
      (sourceIsoExtAddEquiv e (F.obj Y) n)

end Ladic
