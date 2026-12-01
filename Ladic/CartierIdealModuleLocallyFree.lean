/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CartierIdealModuleInvertible

/-! The Cartier ideal is locally free of rank one, and satisfies
Mathlib's locally-free and quasi-coherent sheaf predicates. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}}

def rankOneModuleGenerators {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M : SheafOfModules.{u} R}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (e : SheafOfModules.unit R ≅ M) : M.GeneratingSections where
  I := PUnit
  s := M.freeHomEquiv
    ((coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit R)).hom ≫ e.hom)
  epi := by
    rw [Equiv.symm_apply_apply]
    infer_instance

instance rankOneModuleGenerators_isIso {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M : SheafOfModules.{u} R}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (e : SheafOfModules.unit R ≅ M) : IsIso (rankOneModuleGenerators e).π := by
  change IsIso (M.freeHomEquiv.symm (M.freeHomEquiv
    ((coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit R)).hom ≫ e.hom)))
  rw [Equiv.symm_apply_apply]
  infer_instance

theorem effectiveCartier_idealModule_rankOne (D : EffectiveCartierDivisorData X)
    (x : X) : ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty (SheafOfModules.unit (X.ringCatSheaf.over U.1) ≅
        (idealSheafModule D.idealSheaf).over U.1) := by
  obtain ⟨U, hx, g, hreg, hI⟩ := D.locally_principal_regular x
  have hg : g ∈ D.idealSheaf.ideal U := by
    rw [hI]
    exact Ideal.mem_span_singleton_self g
  let φ := idealSheafModuleLocalFrame D.idealSheaf U g hg
  haveI : IsIso φ := idealSheafModuleLocalFrame_isIso D.idealSheaf U g hg hreg hI
  exact ⟨U, hx, ⟨asIso φ⟩⟩

def effectiveCartier_idealModule_localGenerators (D : EffectiveCartierDivisorData X) :
    (idealSheafModule D.idealSheaf).LocalGeneratorsData where
  I := X
  X x := (effectiveCartier_idealModule_rankOne D x).choose.1
  coversTop W := by
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    refine ⟨W ⊓ (effectiveCartier_idealModule_rankOne D x).choose.1,
      homOfLE inf_le_left, ?_, ?_⟩
    · exact ⟨x, ⟨homOfLE inf_le_right⟩⟩
    · exact ⟨hx, (effectiveCartier_idealModule_rankOne D x).choose_spec.1⟩
  generators x := rankOneModuleGenerators
    (effectiveCartier_idealModule_rankOne D x).choose_spec.2.some

instance effectiveCartier_idealModule_localGenerators_locallyFree
    (D : EffectiveCartierDivisorData X) :
    (effectiveCartier_idealModule_localGenerators D).IsLocallyFreeData where
  isIso x := by
    exact rankOneModuleGenerators_isIso
      (effectiveCartier_idealModule_rankOne D x).choose_spec.2.some

theorem effectiveCartier_idealModule_isLocallyFree (D : EffectiveCartierDivisorData X) :
    (idealSheafModule D.idealSheaf).IsLocallyFree :=
  (effectiveCartier_idealModule_localGenerators D).isLocallyFree

end Ladic
