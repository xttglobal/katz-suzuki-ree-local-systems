/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverRefinedFrameCoefficient

/-! Restrict the same transition coefficient to a smaller overlap. The
formula retains both original frame applications and the original
structure-sheaf restriction. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} (M : X.Modules)

theorem nativeOverRefinedFrameComponent {A B W : X.Opens}
    (i : W ⟶ A) (j : W ⟶ B)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B))
    (V : Over W) (r : Γ(X, V.left)) :
    ((localLineRefinementIso M i eA).inv ≫
      (localLineRefinementIso M j eB).hom).val.app (op V) r =
    eB.hom.val.app (op (Over.mk (V.hom ≫ j)))
      (eA.inv.val.app (op (Over.mk (V.hom ≫ i))) r) := by
  rfl

theorem nativeOverRefinedFrameCoefficient_restrict {A B W V : X.Opens}
    (i : W ⟶ A) (j : W ⟶ B) (h : V ⟶ W)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B)) :
    nativeOverUnitEndomorphismCoefficient V
      ((localLineRefinementIso M (h ≫ i) eA).inv ≫
        (localLineRefinementIso M (h ≫ j) eB).hom) =
    X.presheaf.map h.op
      (nativeOverUnitEndomorphismCoefficient W
        ((localLineRefinementIso M i eA).inv ≫
          (localLineRefinementIso M j eB).hom)) := by
  let φ := (localLineRefinementIso M i eA).inv ≫
    (localLineRefinementIso M j eB).hom
  have he : nativeOverUnitEndomorphismCoefficient V
      ((localLineRefinementIso M (h ≫ i) eA).inv ≫
        (localLineRefinementIso M (h ≫ j) eB).hom) =
      φ.val.app (op (Over.mk h)) (1 : Γ(X, V)) := by
    exact (nativeOverRefinedFrameCoefficient M (h ≫ i) (h ≫ j) eA eB).trans
      (nativeOverRefinedFrameComponent M i j eA eB (Over.mk h) (1 : Γ(X, V))).symm
  have hc := nativeOverUnitEndomorphismCoefficient_apply W φ (Over.mk h) (1 : Γ(X, V))
  change φ.val.app (op (Over.mk h)) (1 : Γ(X, V)) =
    (1 : Γ(X, V)) * X.presheaf.map h.op (nativeOverUnitEndomorphismCoefficient W φ) at hc
  exact he.trans (hc.trans (one_mul
    (X.presheaf.map h.op (nativeOverUnitEndomorphismCoefficient W φ))))

end Ladic
