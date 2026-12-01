/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientLift

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X : Scheme.{u}} {K : Type v} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]
  (M : SheafOfModules.{max u v} (coefficientRing X K)) (U : X.ProEt)

/-- A local trivialization survives enlargement of the coefficient universe. -/
noncomputable def liftCoefficientModuleLocalLineIso
    (e : M.over U ≅ SheafOfModules.unit ((coefficientRing X K).over U)) :
    (liftCoefficientModule M).over U ≅
      SheafOfModules.unit ((coefficientRing X (ULift.{u + 1} K)).over U) where
  hom.val.app W := ModuleCat.ofHom
    (X := ((liftCoefficientModule M).over U).val.obj W)
    (Y := (SheafOfModules.unit ((coefficientRing X (ULift.{u + 1} K)).over U)).val.obj W) {
    toFun := fun s => continuousCoefficientLiftEquiv.symm (e.hom.val.app W s.down)
    map_add' := by
      intro s t
      exact congrArg continuousCoefficientLiftEquiv.symm ((e.hom.val.app W).hom.map_add s.down t.down)
    map_smul' := by
      intro r s
      exact congrArg continuousCoefficientLiftEquiv.symm
        ((e.hom.val.app W).hom.map_smul (continuousCoefficientLiftEquiv r) s.down) }
  hom.val.naturality {W T} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact congrArg continuousCoefficientLiftEquiv.symm
      (PresheafOfModules.naturality_apply e.hom.val g s.down)
  inv.val.app W := ModuleCat.ofHom
    (X := (SheafOfModules.unit ((coefficientRing X (ULift.{u + 1} K)).over U)).val.obj W)
    (Y := ((liftCoefficientModule M).over U).val.obj W) {
    toFun := fun s => ULift.up (e.inv.val.app W (continuousCoefficientLiftEquiv s))
    map_add' := by intro s t; exact congrArg ULift.up ((e.inv.val.app W).hom.map_add (continuousCoefficientLiftEquiv s) (continuousCoefficientLiftEquiv t))
    map_smul' := by
      intro r s
      exact congrArg ULift.up ((e.inv.val.app W).hom.map_smul
        (continuousCoefficientLiftEquiv r) (continuousCoefficientLiftEquiv s)) }
  inv.val.naturality {W T} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact congrArg ULift.up (PresheafOfModules.naturality_apply e.inv.val g
      (continuousCoefficientLiftEquiv s))
  hom_inv_id := by
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact congrArg ULift.up
      (congrArg (fun t => t.val.app W s.down) e.hom_inv_id)
  inv_hom_id := by
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact congrArg continuousCoefficientLiftEquiv.symm
      (congrArg (fun t => t.val.app W (continuousCoefficientLiftEquiv s)) e.inv_hom_id)
end Ladic
