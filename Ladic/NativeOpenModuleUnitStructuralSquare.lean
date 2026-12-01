/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenModuleUnitRestrictionSquare

/-! A typed structural-module square, independent of a concrete pair of
overlapping opens or of the coefficient evaluated on that overlap. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
theorem nativeOpenModuleUnitStructuralSquare {X : Scheme.{u}}
    (U W : X.Opens) (h : W ≤ U) :
    nativeOpenUnitStructureMap U.ι ≫
      nativeOpenModuleRestrictionMap U W h (SheafOfModules.unit U.toScheme.ringCatSheaf) ≫
        (Scheme.Modules.pushforward W.ι).map
          (Scheme.Modules.restrictUnitIso (X.homOfLE h)).hom =
      nativeOpenUnitStructureMap W.ι := by
  simpa only [nativeOpenUnitStructureMap, nativeOpenModuleRestrictionMap,
    Adjunction.homEquiv_unit, Category.assoc] using
    nativeOpenModuleUnitRestriction_square U W h

end Ladic
