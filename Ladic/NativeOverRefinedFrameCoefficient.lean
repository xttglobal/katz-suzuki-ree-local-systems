/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.LocalLineRefinement
import Ladic.NativeOverUnitEndomorphismCoordinate

/-! The coefficient of the refined-frame transition is exactly the
application of the two original frames on the same smaller open. This is
the interface between rational transition normalization and native
binary section gluing. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} (M : X.Modules)

theorem nativeOverRefinedFrameCoefficient {A B W : X.Opens}
    (i : W ⟶ A) (j : W ⟶ B)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B)) :
    nativeOverUnitEndomorphismCoefficient W
      ((localLineRefinementIso M i eA).inv ≫ (localLineRefinementIso M j eB).hom) =
    eB.hom.val.app (op (Over.mk j))
      (eA.inv.val.app (op (Over.mk i)) (1 : Γ(X, W))) := by
  rfl

end Ladic
