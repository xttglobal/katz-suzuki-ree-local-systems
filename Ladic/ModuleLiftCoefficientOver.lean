/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleCoefficientEquivalence
public import Ladic.ModuleSheafULift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-! Slice compatibility for universe lift and coefficient restriction. The
comparison maps are identity maps on the original section elements. -/

@[expose] public noncomputable section
universe u v w z t s
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type t} [Category.{s} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {S : Sheaf J RingCat.{v}}

/-- Restrict the coefficient maps to a slice site. -/
def moduleCoefficientMapOver (a : ModuleCoefficientMap R.obj S.obj) (U : C) :
    ModuleCoefficientMap (R.over U).obj (S.over U).obj where
  app V := a.app (op V.unop.left)
  naturality f r := a.naturality f.unop.left.op r

/-- Coefficient restriction commutes with the module restriction to the
slice; both sides have the same sections and coefficient action. -/
def moduleCoefficientRestrictionOverIso (a : ModuleCoefficientMap R.obj S.obj)
    (M : SheafOfModules.{w} S) (U : C) :
    ((moduleSheafCoefficientRestriction a).obj M).over U ≅
      (moduleSheafCoefficientRestriction (moduleCoefficientMapOver a U)).obj (M.over U) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ => Iso.refl _) (by intros; ext x; rfl))

/-- Universe lift commutes with the module restriction to a slice. -/
def moduleSheafULiftOverIso (M : SheafOfModules.{w} R) (U : C) :
    (moduleSheafULift.{u,w,z} M).over U ≅ moduleSheafULift.{u,w,z} (M.over U) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ => Iso.refl _) (by intros; ext x; rfl))

end Ladic
