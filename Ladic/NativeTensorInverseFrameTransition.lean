/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeTensorInverseFrame
import Ladic.NativeOverRefinedFrameCoefficient
import Ladic.NativeOverLineFrameTransition

/-! Transition coefficients of compatible tensor-inverse frames multiply
to one. This is proved through the same specified tensor pairing on the
overlap; no duality identification or independently chosen inverse frames
enter the comparison. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
variable {X : Scheme.{u}} (M N : X.Modules)

theorem nativeTensorInverseFrameTransition_mul
    (P : moduleTensor (R := X.sheaf.obj) N M ≅ SheafOfModules.unit X.ringCatSheaf)
    {A B W : X.Opens} (i : W ⟶ A) (j : W ⟶ B)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B)) :
    nativeOverUnitEndomorphismCoefficient W
      ((localLineRefinementIso M i eA).inv ≫ (localLineRefinementIso M j eB).hom) *
    nativeOverUnitEndomorphismCoefficient W
      ((localLineRefinementIso N i (nativeTensorInverseFrame M N A P eA)).inv ≫
        (localLineRefinementIso N j (nativeTensorInverseFrame M N B P eB)).hom) = 1 := by
  let qA := nativeTensorInverseFrame M N A P eA
  let qB := nativeTensorInverseFrame M N B P eB
  let Vi : Over A := Over.mk i
  let Vj : Over B := Over.mk j
  let m : Γ(M, W) := eA.inv.val.app (op Vi) (1 : Γ(X, W))
  let n : Γ(N, W) := qA.inv.val.app (op Vi) (1 : Γ(X, W))
  have hm : eA.hom.val.app (op Vi) m = (1 : Γ(X, W)) := by
    exact congrArg (fun f : SheafOfModules.unit (X.ringCatSheaf.over A) ⟶
      SheafOfModules.unit (X.ringCatSheaf.over A) =>
        (show Γ(X, W) from f.val.app (op Vi) (1 : Γ(X, W)))) eA.inv_hom_id
  have hn : qA.hom.val.app (op Vi) n = (1 : Γ(X, W)) := by
    exact congrArg (fun f : SheafOfModules.unit (X.ringCatSheaf.over A) ⟶
      SheafOfModules.unit (X.ringCatSheaf.over A) =>
        (show Γ(X, W) from f.val.app (op Vi) (1 : Γ(X, W)))) qA.inv_hom_id
  have hA := nativeTensorInverseFrame_pairing M N A P eA Vi n m
  have hB := nativeTensorInverseFrame_pairing M N B P eB Vj n m
  have hpair : (show Γ(X, W) from eB.hom.val.app (op Vj) m) *
      (show Γ(X, W) from qB.hom.val.app (op Vj) n) = (1 : Γ(X, W)) := by
    exact hB.symm.trans (hA.trans (by rw [hm, hn, one_mul]))
  rw [nativeOverRefinedFrameCoefficient M i j eA eB,
    nativeOverRefinedFrameCoefficient N i j qA qB]
  exact hpair

theorem nativeTensorInverseFrameTransition_rational
    [IsIntegral X] (P : moduleTensor (R := X.sheaf.obj) N M ≅
      SheafOfModules.unit X.ringCatSheaf)
    {A B W : X.Opens} [Nonempty W] (i : W ⟶ A) (j : W ⟶ B)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B)) :
    X.germToFunctionField W
      (nativeOverUnitEndomorphismCoefficient W
        ((localLineRefinementIso N i (nativeTensorInverseFrame M N A P eA)).inv ≫
          (localLineRefinementIso N j (nativeTensorInverseFrame M N B P eB)).hom)) =
    (X.germToFunctionField W
      (nativeOverUnitEndomorphismCoefficient W
        ((localLineRefinementIso M i eA).inv ≫ (localLineRefinementIso M j eB).hom)))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  exact (map_mul (X.germToFunctionField W).hom _ _).symm.trans
    ((congrArg (X.germToFunctionField W).hom
      (nativeTensorInverseFrameTransition_mul M N P i j eA eB)).trans (map_one _))

end Ladic
