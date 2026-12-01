/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartGeometricCohomologyFunctoriality

/-! Restriction along a site functor which is continuous in both
directions of the sheaf constructions has the specified action on
constant sections. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (u : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [u.IsCocontinuous J K]
local notation "R" => u.sheafPushforwardContinuous Ab.{1} J K
local notation "G" => reductionInverseImage u J K Ab.{1}

def literalRestrictionGeometricIso : R ≅ G :=
  Functor.isoWhiskerLeft R (sheafificationNatIso J Ab.{1})

def literalRestrictionConstantIso (Λ : Ab.{1}) :
    (R).obj ((constantSheaf K Ab.{1}).obj Λ) ≅ (constantSheaf J Ab.{1}).obj Λ :=
  (literalRestrictionGeometricIso u J K).app _ ≪≫ (reductionConstantIso u J K Ab.{1}).app Λ

variable (Λ : Ab.{1})
local notation "C₀" => (Functor.const Cᵒᵖ).obj Λ
local notation "D₀" => (Functor.const Dᵒᵖ).obj Λ

theorem literalRestrictionConstant_inv_unit :
    toSheafify J C₀ ≫ (literalRestrictionConstantIso u J K Λ).inv.hom =
      Functor.whiskerLeft u.op (toSheafify K D₀) := by
  let a := Functor.whiskerLeft u.op (toSheafify K D₀)
  let M := (R).obj ((constantSheaf K Ab.{1}).obj Λ)
  change toSheafify J C₀ ≫ ((reductionSheafificationIso u J K Ab.{1}).inv.app D₀).hom ≫ (sheafificationIso M).inv.hom = a
  rw [reductionSheafificationIso_inv_app,← Category.assoc]
  have hn := (sheafificationAdjunction J Ab.{1}).unit.naturality a
  change a ≫ toSheafify J M.obj = toSheafify J C₀ ≫ ((presheafToSheaf J Ab.{1}).map a).hom at hn
  rw [← hn,Category.assoc]
  have id : toSheafify J M.obj ≫ (sheafificationIso M).inv.hom = 𝟙 _ :=
    congrArg (fun f => f.hom) (sheafificationIso M).hom_inv_id
  rw [id]
  exact Category.comp_id a

theorem literalRestrictionConstant_section (U : Cᵒᵖ) (z : Λ) :
    (literalRestrictionConstantIso u J K Λ).hom.hom.app U ((toSheafify K D₀).app (u.op.obj U) z) =
      (toSheafify J C₀).app U z := by
  let e := literalRestrictionConstantIso u J K Λ
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (literalRestrictionConstant_inv_unit u J K Λ) U) z
  change e.inv.hom.app U ((toSheafify J C₀).app U z) = _ at h
  exact (congrArg (e.hom.hom.app U) h.symm).trans (congrArg (fun f => f.hom.app U ((toSheafify J C₀).app U z)) e.inv_hom_id)
end Katz.AnalyticSite
