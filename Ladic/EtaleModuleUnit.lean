/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleCoefficientMapIso
public import Ladic.ModulePullbackFiniteFree

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u₁ v₁ u₂ v₂ u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- An isomorphism on a diagram extends to its preserved limit. -/
theorem natTrans_isIso_at_limit
    {C D J : Type*} [Category* C] [Category* D] [Category* J]
    (K : J ⥤ C) {L L' : C ⥤ D} (α : L ⟶ L')
    [IsIso (Functor.whiskerLeft K α)] (c : Cone K) (hc : IsLimit c)
    [PreservesLimit K L] [PreservesLimit K L'] : IsIso (α.app c.pt) := by
  let e := IsLimit.conePointsIsoOfNatIso
    (isLimitOfPreserves L hc) (isLimitOfPreserves L' hc) (asIso (Functor.whiskerLeft K α))
  have he : α.app c.pt = e.hom := by
    apply (isLimitOfPreserves L' hc).hom_ext
    intro j
    rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
    exact (α.naturality (c.π.app j)).symm
  rw [he]
  infer_instance

section General
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [F.IsContinuous J K] {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) [IsIso φ]

theorem moduleUnitToPushforward_isIso : IsIso (SheafOfModules.unitToPushforwardObjUnit φ) := by
  haveI : IsIso ((SheafOfModules.toSheaf S).map (SheafOfModules.unitToPushforwardObjUnit φ)) := by
    change IsIso ((sheafCompose J (forget₂ RingCat AddCommGrpCat)).map φ)
    infer_instance
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf S)

variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] [F.Final]

/-- The adjunction unit is an isomorphism on the coefficient line. -/
theorem moduleAdjunctionUnit_line_isIso :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app (SheafOfModules.unit S)) := by
  haveI := moduleUnitToPushforward_isIso φ
  exact IsIso.of_isIso_fac_right
    (show (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app (SheafOfModules.unit S) ≫
      (SheafOfModules.pushforward φ).map (SheafOfModules.pullbackObjUnitToUnit φ) =
        SheafOfModules.unitToPushforwardObjUnit φ from
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ))

/-- The adjunction unit is an isomorphism on every finite free module. -/
theorem moduleAdjunctionUnit_finiteFree_isIso (r : ℕ) :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app (finiteFree S r)) := by
  let d := Discrete.functor (fun _ : Fin r => SheafOfModules.unit S)
  let η := (SheafOfModules.pullbackPushforwardAdjunction φ).unit
  haveI (i : Discrete (Fin r)) : IsIso ((Functor.whiskerLeft d η).app i) :=
    moduleAdjunctionUnit_line_isIso φ
  haveI : IsIso (Functor.whiskerLeft d η) := NatIso.isIso_of_isIso_app _
  exact natTrans_isIso_at_limit d η (limit.cone d) (limit.isLimit d)
end General

open AlgebraicGeometry AlgebraicGeometry.Scheme
variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [DiscreteTopology K]

theorem etaleModuleAdjunctionUnit_finiteFree_isIso (r : ℕ) :
    IsIso ((etaleModuleAdjunction X K).unit.app (finiteFree (etaleCoefficientRing X K) r)) :=
  moduleAdjunctionUnit_finiteFree_isIso (etaleCoefficientMap X K) r

end Ladic
