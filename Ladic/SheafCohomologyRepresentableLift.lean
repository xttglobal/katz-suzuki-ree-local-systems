/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafCohomologyRepresentableSections
public import Ladic.ExtOneInjectivePresentation

/-! A degree-one class over a site object vanishes if its
injective-cokernel section lifts. This uses the defining representable Ext
group directly and requires no identification with slice cohomology. -/

@[expose] public noncomputable section
universe u w
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{u})]

theorem sheafRepresentableHOne_eq_zero_of_section_lift
    (F : Sheaf J AddCommGrpCat.{u}) (U : C) (x : F.H' 1 U)
    (b : (Injective.under F).obj.obj (op U))
    (hb : (cokernel.π (Injective.ι F)).hom.app (op U) b =
      freeAbelianRepresentableHomAddEquiv J U (cokernel (Injective.ι F))
        (extOneInjectiveCokernelLift (freeAbelianRepresentableSheaf J U) F x)) : x = 0 := by
  let q := extOneInjectiveCokernelLift (freeAbelianRepresentableSheaf J U) F x
  let a := (freeAbelianRepresentableHomAddEquiv J U (Injective.under F)).symm b
  have ha : a ≫ cokernel.π (Injective.ι F) = q := by
    apply (freeAbelianRepresentableHomAddEquiv J U (cokernel (Injective.ι F))).injective
    rw [freeAbelianRepresentableHomAddEquiv_naturality]
    exact (congrArg ((cokernel.π (Injective.ι F)).hom.app (op U))
      ((freeAbelianRepresentableHomAddEquiv J U (Injective.under F)).apply_symm_apply b)).trans hb
  calc
    x = (Ext.mk₀ q).comp (injectiveCokernelSequence_shortExact F).extClass
        (by rfl : 0 + 1 = 1) :=
      (extOneInjectiveCokernelLift_boundary (freeAbelianRepresentableSheaf J U) F x).symm
    _ = 0 := by
      rw [← ha, ← Ext.mk₀_comp_mk₀_assoc]
      change (Ext.mk₀ a).comp
        ((Ext.mk₀ (injectiveCokernelSequence F).g).comp
          (injectiveCokernelSequence_shortExact F).extClass (by rfl : 0 + 1 = 1))
        (by rfl : 0 + 1 = 1) = 0
      rw [(injectiveCokernelSequence_shortExact F).comp_extClass, Ext.comp_zero]

theorem sheafRepresentableHOne_subsingleton_of_cokernel_surjective
    (F : Sheaf J AddCommGrpCat.{u}) (U : C)
    (hs : Function.Surjective ((cokernel.π (Injective.ι F)).hom.app (op U))) :
    Subsingleton (F.H' 1 U) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨b, hb⟩ := hs
    (freeAbelianRepresentableHomAddEquiv J U (cokernel (Injective.ι F))
      (extOneInjectiveCokernelLift (freeAbelianRepresentableSheaf J U) F x))
  exact sheafRepresentableHOne_eq_zero_of_section_lift F U x b hb

end Ladic
