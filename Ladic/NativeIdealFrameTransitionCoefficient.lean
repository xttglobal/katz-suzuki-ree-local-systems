/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeIdealTensorFrameFactorization
import Ladic.NativeOverRefinedFrameCoefficient

/-! The transition between two ideal frames compares their inclusion
coefficients on the same original overlap. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} (I : X.IdealSheafData)

theorem nativeIdealFrameTransition_coefficient {A B W : X.Opens}
    (i : W ⟶ A) (j : W ⟶ B)
    (eA : (idealSheafModule I).over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : (idealSheafModule I).over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B))
    (a : Γ(X, A)) (b : Γ(X, B))
    (ha : nativeOverUnitEndomorphismCoefficient A
      (eA.inv ≫ (idealSheafModuleι I).over A) = a)
    (hb : nativeOverUnitEndomorphismCoefficient B
      (eB.inv ≫ (idealSheafModuleι I).over B) = b) :
    nativeOverUnitEndomorphismCoefficient W
      ((localLineRefinementIso (idealSheafModule I) i eA).inv ≫
        (localLineRefinementIso (idealSheafModule I) j eB).hom) *
      X.presheaf.map j.op b = X.presheaf.map i.op a := by
  let r := eA.inv.val.app (op (Over.mk i)) (1 : Γ(X, W))
  have hA := nativeOverUnitEndomorphismCoefficient_apply A
    (eA.inv ≫ (idealSheafModuleι I).over A) (Over.mk i) (1 : Γ(X, W))
  change (show Γ(X, W) from r.val) =
    (1 : Γ(X, W)) * X.presheaf.map i.op
      (nativeOverUnitEndomorphismCoefficient A
        (eA.inv ≫ (idealSheafModuleι I).over A)) at hA
  rw [ha, one_mul] at hA
  have hB := nativeIdealFrame_value I B eB (Over.mk j) r
  rw [hb] at hB
  rw [nativeOverRefinedFrameCoefficient]
  exact hB.symm.trans hA

theorem nativeIdealFrameTransition_unitCoefficient {A B W : X.Opens}
    (i : W ⟶ A) (j : W ⟶ B)
    (eA : (idealSheafModule I).over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : (idealSheafModule I).over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B))
    (a : Γ(X, A))
    (ha : nativeOverUnitEndomorphismCoefficient A
      (eA.inv ≫ (idealSheafModuleι I).over A) = a)
    (hb : nativeOverUnitEndomorphismCoefficient B
      (eB.inv ≫ (idealSheafModuleι I).over B) = 1) :
    nativeOverUnitEndomorphismCoefficient W
      ((localLineRefinementIso (idealSheafModule I) i eA).inv ≫
        (localLineRefinementIso (idealSheafModule I) j eB).hom) =
      X.presheaf.map i.op a := by
  simpa only [map_one, mul_one] using
    nativeIdealFrameTransition_coefficient I i j eA eB a 1 ha hb

end Ladic
