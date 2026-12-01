/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOpenLineStalkModule

/-! The line coordinate is linear for Mathlib's colimit module structure
on the stalk, as follows from equality of scalar actions. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : CommRingCat.{u}} {Y : Scheme.{u}}
  (f : Spec R ⟶ Y) [IsOpenImmersion f]
  (M : Y.Modules) (N : (Spec R).Modules)
  (e : (Scheme.Modules.restrictFunctor f).obj M ≅ N)
  (c : N ≅ SheafOfModules.unit (Spec R).ringCatSheaf)

def nativeOpenLineStalkNativeLinearCoordinate (x : Spec R) :
    M.presheaf.stalk (f x) ≃ₗ[Y.presheaf.stalk (f x)] Y.presheaf.stalk (f x) where
  __ := Iso.addCommGroupIsoToAddEquiv (nativeOpenLineStalkCoordinate f M N e c x)
  map_smul' r ω := by
    letI := nativeOpenLineStalkModule f M N e c x
    have h := congrFun (congrFun (nativeOpenLineStalkModule_nativeScalarCompatibility f M N e c x) r) ω
    have hs := (nativeOpenLineStalkLinearCoordinate f M N e c x).map_smul r ω
    exact (congrArg (nativeOpenLineStalkCoordinate f M N e c x).hom h).symm.trans hs

end Ladic
