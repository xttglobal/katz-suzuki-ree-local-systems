/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverRestrictionFrameCoefficient
import Mathlib.AlgebraicGeometry.AffineScheme

/-! An over-frame on an affine open gives a frame on its specified
Spec-of-sections chart, retaining the original module. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def nativeAffineOverFrameSpecIso {X : Scheme.{u}} (M : X.Modules) (U : X.affineOpens)
    (e : M.over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1)) :
    M.restrict U.2.fromSpec ≅ SheafOfModules.unit (Spec Γ(X, U.1)).ringCatSheaf :=
  (Scheme.Modules.restrictFunctorComp U.2.isoSpec.inv U.1.ι).app M ≪≫
    (Scheme.Modules.restrictFunctor U.2.isoSpec.inv).mapIso
      (nativeOverRestrictionFrameIso M U.1 e) ≪≫
    Scheme.Modules.restrictUnitIso U.2.isoSpec.inv

end Ladic
