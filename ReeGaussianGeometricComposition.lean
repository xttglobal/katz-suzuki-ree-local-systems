/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartSpecializationCohomology
import ReeCohomologyExtVanishing

/-! Vanishing after restriction to a chart may be checked in two steps:
first restrict on the algebraic site, then specialize to the analytic
site. This comparison holds for every cocontinuous pair of functors. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite Ladic
open Katz.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (u : C ⥤ D) (v : D ⥤ E) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (H : GrothendieckTopology E) [u.IsCocontinuous J K] [v.IsCocontinuous K H]
local instance geometricGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} C := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
local notation "I₁" => reductionInverseImage u J K Ab.{1}
local notation "I₂" => reductionInverseImage v K H Ab.{1}
local notation "I₃" => reductionInverseImage (u ⋙ v) J H Ab.{1}
local notation "Z" => AddCommGrpCat.of (ULift.{1} ℤ)

def geometricInverseImageCompIso : I₂ ⋙ I₁ ≅ I₃ := by
  let Q := sheafToPresheaf H Ab.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj v.op
  exact Functor.isoWhiskerLeft Q (reductionSheafificationIso u J K Ab.{1})

section
variable {J K u}
local instance geometricLeftAdjoint : (I₁).IsLeftAdjoint := (reductionAdjunction u J K Ab.{1}).isLeftAdjoint
local instance geometricAdditive : (I₁).Additive := Functor.additive_of_preserves_binary_products I₁
private theorem geometricExact_zero_iff (Λ : Ab.{1}) (i : ℕ)
    (x : ((constantSheaf K Ab.{1}).obj Λ).H.{1} i) :
    geometricCohomology u J K Λ i x = 0 ↔ (x.mapExactFunctor I₁ : Ext.{1} _ _ i) = 0 := by
  let e := reductionConstantIso u J K Ab.{1}
  change ((Ext.mk₀ (e.inv.app Z)).comp (x.mapExactFunctor I₁) (zero_add i)).comp (Ext.mk₀ (e.hom.app Λ)) (add_zero i) = 0 ↔ _
  rw [postIso_ext_zero_iff,preIso_ext_zero_iff]
end

theorem geometricCohomology_comp_zero_iff [hc : (u ⋙ v).IsCocontinuous J H] (Λ : Ab.{1}) (i : ℕ)
    (x : ((constantSheaf H Ab.{1}).obj Λ).H.{1} i) :
    geometricCohomology (u ⋙ v) J H Λ i x = 0 ↔
    geometricCohomology u J K Λ i (geometricCohomology v K H Λ i x) = 0 := by
  letI : (I₁).IsLeftAdjoint := (reductionAdjunction u J K Ab.{1}).isLeftAdjoint
  letI : (I₂).IsLeftAdjoint := (reductionAdjunction v K H Ab.{1}).isLeftAdjoint
  letI : (I₃).IsLeftAdjoint := (reductionAdjunction (u ⋙ v) J H Ab.{1}).isLeftAdjoint
  letI : (I₁).Additive := Functor.additive_of_preserves_binary_products I₁
  letI : (I₂).Additive := Functor.additive_of_preserves_binary_products I₂
  letI : (I₃).Additive := Functor.additive_of_preserves_binary_products I₃
  let e := geometricInverseImageCompIso u v J K H
  let d := reductionConstantIso v K H Ab.{1}
  have hh := ext_mapExactFunctor_higher_naturality (I₂ ⋙ I₁) I₃ e.hom i x
  rw [geometricExact_zero_iff,geometricExact_zero_iff]
  rw [← preIso_ext_zero_iff (e.hom.app _) i,← hh,postIso_ext_zero_iff,
    ext_mapExactFunctor_compFunctor]
  change _ ↔ ((((Ext.mk₀ (d.inv.app Z)).comp (x.mapExactFunctor I₂) (zero_add i)).comp (Ext.mk₀ (d.hom.app Λ)) (add_zero i)).mapExactFunctor I₁ : Ext.{1} _ _ i) = 0
  simp only [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀]
  rw [postIso_ext_zero_iff,preIso_ext_zero_iff]

end Katz.AnalyticSite
