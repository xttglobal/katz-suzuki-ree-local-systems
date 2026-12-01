/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOverUnitEndomorphismCoordinate
public import Ladic.NativeGlobalSectionUnitMap

/-! The coefficient in any over-site line frame is the value of that
frame on the restriction of the same global section. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeOverGlobalSectionCoefficient {X : Scheme.{u}} (M : X.Modules)
    (s : Γ(M, ⊤)) (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    nativeOverUnitEndomorphismCoefficient U
      ((nativeGlobalSectionUnitMap M s).over U ≫ e.hom) =
        e.hom.val.app (op (Over.mk (𝟙 U)))
          (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) := by
  change e.hom.val.app (op (Over.mk (𝟙 U)))
    (Scheme.Modules.Hom.app (nativeGlobalSectionUnitMap M s) U (1 : Γ(X, U))) = _
  rw [nativeGlobalSectionUnitMap_one]

end Ladic
