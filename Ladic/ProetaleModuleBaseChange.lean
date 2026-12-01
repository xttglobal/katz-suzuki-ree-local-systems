/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmCohomologyPullback
public import Ladic.ProetaleLargeStructureRing
public import Ladic.ModuleLineFrameSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-! The lifted structural ring map and associated module pushforward along
arbitrary geometric pro-etale base change. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def largeProetaleStructureBaseChange :
    largeProetaleStructureRing Y ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous CommRingCat.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).obj (largeProetaleStructureRing X) where
  hom :=
    { app := fun U => CommRingCat.ofHom ((proetaleStructureBaseChange f).hom.app U).hom.ulift
      naturality := by
        intro U V h
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        apply ULift.ext
        exact ConcreteCategory.congr_hom ((proetaleStructureBaseChange f).hom.naturality h) a.down }

def proetaleModuleRingMap :
    frameCoefficientRing (largeProetaleStructureRing Y) ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous RingCat.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).obj
        (frameCoefficientRing (largeProetaleStructureRing X)) where
  hom := Functor.whiskerRight (largeProetaleStructureBaseChange f).hom (forget₂ _ RingCat)

theorem proetaleModuleRingMap_app (U : Y.ProEtᵒᵖ)
    (a : (largeProetaleStructureRing Y).obj.obj U) :
    (proetaleModuleRingMap f).hom.app U a =
      ULift.up ((CategoryTheory.Limits.pullback.fst U.unop.hom f).appTop a.down) := rfl

theorem largeProetaleStructureBaseChange_units (U : Y.ProEtᵒᵖ)
    (a : ((largeProetaleStructureRing Y).obj.obj U)ˣ) :
    (proetaleGmBaseChange f).hom.app U
      ((largeProetaleStructureUnitsIso Y).hom.hom.app U (Additive.ofMul a)) =
    (largeProetaleStructureUnitsIso X).hom.hom.app ((proetaleBaseChange f).op.obj U)
      (Additive.ofMul (Units.map ((largeProetaleStructureBaseChange f).hom.app U).hom.toMonoidHom a)) := by
  apply ULift.ext
  apply Additive.toMul.injective
  apply Units.ext
  rfl

end Ladic
