/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoveringModule
public import Ladic.CoefficientLift

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X : Scheme.{u}} {K : Type u} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- Universe enlargement commutes with the covering coefficient module. -/
noncomputable def coveringCoefficientLiftIso (U : X.ProEt) :
    liftCoefficientModule (coveringModule (coefficientRing X K) U) ≅
      coveringModule (coefficientRing X (ULift.{u + 1} K)) U where
  hom.val.app V := ModuleCat.ofHom
    (X := (liftCoefficientModule (coveringModule (coefficientRing X K) U)).val.obj V)
    (Y := (coveringModule (coefficientRing X (ULift.{u + 1} K)) U).val.obj V) {
      toFun := fun s => continuousCoefficientLiftEquiv.symm s.down
      map_add' := by intro s t; exact map_add _ _ _
      map_smul' := by intro r s; rfl }
  hom.val.naturality g := by ext s; rfl
  inv.val.app V := ModuleCat.ofHom
    (X := (coveringModule (coefficientRing X (ULift.{u + 1} K)) U).val.obj V)
    (Y := (liftCoefficientModule (coveringModule (coefficientRing X K) U)).val.obj V) {
      toFun := fun s => ULift.up (continuousCoefficientLiftEquiv s)
      map_add' := by intro s t; rfl
      map_smul' := by intro r s; rfl }
  inv.val.naturality g := by ext s; rfl
  hom_inv_id := by ext V s; rfl
  inv_hom_id := by ext V s; rfl

end Ladic
