/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneInjectivePresentation
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! Map a short exact presentation into a fixed injective presentation,
retaining its extension class. This is used for the cross-site H1 map,
without assuming inverse images preserve injectives. -/

@[expose] public noncomputable section
universe u v w u' v' w'
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

/-- Extend a prescribed map on the kernel into the fixed injective
embedding of the target, then descend to the cokernel. -/
def shortExactToInjectiveCokernel (S : ShortComplex C) (hS : S.ShortExact)
    (B : C) (b : S.X₁ ⟶ B) : S ⟶ injectiveCokernelSequence B := by
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  let d := Injective.factorThru (b ≫ Injective.ι B) S.f
  have hd : S.f ≫ d = b ≫ Injective.ι B :=
    Injective.comp_factorThru (b ≫ Injective.ι B) S.f
  have hz : S.f ≫ (d ≫ cokernel.π (Injective.ι B)) = 0 := by
    rw [← Category.assoc, Injective.comp_factorThru, Category.assoc,
      cokernel.condition, comp_zero]
  exact ShortComplex.homMk b d (hS.exact.desc _ hz)
    hd.symm (hS.exact.g_desc _ hz).symm

@[simp] theorem shortExactToInjectiveCokernel_τ₁
    (S : ShortComplex C) (hS : S.ShortExact) (B : C) (b : S.X₁ ⟶ B) :
    (shortExactToInjectiveCokernel S hS B b).τ₁ = b := rfl

section Boundary
variable [HasExt.{w} C]

/-- Naturality of the connecting class, with the presenting map retained. -/
theorem shortExact_presentation_boundary_naturality
    (S T : ShortComplex C) (hS : S.ShortExact) (hT : T.ShortExact)
    {Z : C} (q : Z ⟶ S.X₃) (d : S ⟶ T) :
    (Ext.mk₀ (q ≫ d.τ₃)).comp hT.extClass (zero_add 1) =
      ((Ext.mk₀ q).comp hS.extClass (zero_add 1)).comp (Ext.mk₀ d.τ₁) (add_zero 1) := by
  rw [← Ext.mk₀_comp_mk₀_assoc, ← hS.extClass_naturality hT d,
    ← Ext.comp_assoc_of_third_deg_zero]

end Boundary

section ExactFunctor
variable {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exact functoriality of a boundary with the source object transported
by a morphism, such as the canonical constant-integer comparison. -/
theorem exactFunctor_presentation_boundary
    (S : ShortComplex C) (hS : S.ShortExact) {Z : C} (q : Z ⟶ S.X₃)
    {Z' : D} (c : Z' ⟶ F.obj Z) :
    (Ext.mk₀ (c ≫ F.map q)).comp (hS.map_of_exact F).extClass (zero_add 1) =
      (Ext.mk₀ c).comp
        (((Ext.mk₀ q).comp hS.extClass (zero_add 1)).mapExactFunctor F) (zero_add 1) := by
  have hm :
      (((Ext.mk₀ q).comp hS.extClass (zero_add 1)).mapExactFunctor F :
        Ext.{w'} (F.obj Z) (F.obj S.X₁) 1) =
      (Ext.mk₀ (F.map q)).comp (hS.map_of_exact F).extClass (zero_add 1) :=
    (Ext.mapExactFunctor_comp F (Ext.mk₀ q) hS.extClass (zero_add 1)).trans
      (congrArg₂ (fun (a : Ext.{w'} (F.obj Z) (F.obj S.X₃) 0)
          (b : Ext.{w'} (F.obj S.X₃) (F.obj S.X₁) 1) => a.comp b (zero_add 1))
        (Ext.mapExactFunctor_mk₀ F q) (Ext.mapExactFunctor_extClass F hS))
  exact (Ext.mk₀_comp_mk₀_assoc c (F.map q) (hS.map_of_exact F).extClass).symm.trans
    (congrArg (fun z : Ext.{w'} (F.obj Z) (F.obj S.X₁) 1 =>
      (Ext.mk₀ c).comp z (zero_add 1)) hm.symm)

end ExactFunctor
end Ladic
