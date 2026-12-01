/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartConstantComparisonCoherence
import ChartExtTransport

/-! Pullback on constant abelian sheaf cohomology is compatible with
composable cocontinuous site functors and isomorphic site functors. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite Ladic
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (u : C ⥤ D) (v : D ⥤ E) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (H : GrothendieckTopology E) [u.IsCocontinuous J K] [v.IsCocontinuous K H]
local instance chartGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} C := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
local notation "A" => Ab.{1}
local notation "I₁" => reductionInverseImage u J K A
local notation "I₂" => reductionInverseImage v K H A
local notation "I₃" => reductionInverseImage (u ⋙ v) J H A
local notation "C₁" => reductionConstantIso u J K A
local notation "C₂" => reductionConstantIso v K H A
local notation "C₃" => reductionConstantIso (u ⋙ v) J H A
local notation "Z" => AddCommGrpCat.of (ULift.{1} ℤ)
local instance inverseLeftAdj : (I₁).IsLeftAdjoint := (reductionAdjunction u J K A).isLeftAdjoint
local instance inverseAdd : (I₁).Additive := Functor.additive_of_preserves_binary_products I₁

theorem geometricCohomology_eq_transportExt (Λ : A) (d : ℕ)
    (x : ((constantSheaf K A).obj Λ).H.{1} d) :
    geometricCohomology u J K Λ d x = transportExt I₁ ((C₁).app Z) ((C₁).app Λ) x := rfl

theorem geometricCohomology_comp [(u ⋙ v).IsCocontinuous J H] (Λ : A) (d : ℕ)
    (x : ((constantSheaf H A).obj Λ).H.{1} d) :
    geometricCohomology (u ⋙ v) J H Λ d x =
      geometricCohomology u J K Λ d (geometricCohomology v K H Λ d x) := by
  simp only [geometricCohomology_eq_transportExt]
  rw [transportExt_comp]
  let e := geometricInverseImageCompIso u v J K H
  apply (transportExt_iso I₃ (I₂ ⋙ I₁) e.symm _ _ _ _ ?_ ?_ x)
  · exact geometricInverseImageComp_constants u v J K H Z
  · exact geometricInverseImageComp_constants u v J K H Λ

variable {u} {u' : C ⥤ D} [u'.IsCocontinuous J K] (e : u ≅ u')
include e in
theorem geometricCohomology_congr (Λ : A) (d : ℕ)
    (x : ((constantSheaf K A).obj Λ).H.{1} d) :
    geometricCohomology u' J K Λ d x = geometricCohomology u J K Λ d x := by
  simp only [geometricCohomology_eq_transportExt]
  apply transportExt_iso _ _ (inverseImageFunctorIso J K e) _ _ _ _
    (inverseImageFunctorIso_constants J K e Z) (inverseImageFunctorIso_constants J K e Λ)

end Katz.AnalyticSite
