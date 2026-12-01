/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.TensorRightLocalTrivialization
import Ladic.NativeGeometricPicardCore

/-! Compatible frames on the tensor inverse of a line. The frame is
constructed from the specified tensor-to-unit isomorphism and the
original frame, not from an independently chosen trivialization. The
specified tensor pairing then equals the product of the two frame
coefficients on every smaller open. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
variable {X : Scheme.{u}} (M N : X.Modules)

def nativeTensorInverseFrame (U : X.Opens)
    (P : moduleTensor (R := X.sheaf.obj) N M ≅ SheafOfModules.unit X.ringCatSheaf)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    N.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) :=
  (tensorRightLocalIso (R := X.sheaf.obj) U N e).symm ≪≫
    (SheafOfModules.overFunctor X.ringCatSheaf U).mapIso P

theorem nativeTensorInverseFrame_pairing (U : X.Opens)
    (P : moduleTensor (R := X.sheaf.obj) N M ≅ SheafOfModules.unit X.ringCatSheaf)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (V : Over U) (n : Γ(N, V.left)) (m : Γ(M, V.left)) :
    P.hom.val.app (op V.left)
      ((moduleTensorUnit N M).app (op V.left) (n ⊗ₜ[Γ(X, V.left)] m)) =
      (show Γ(X, V.left) from e.hom.val.app (op V) m) *
        (show Γ(X, V.left) from
          (nativeTensorInverseFrame M N U P e).hom.val.app (op V) n) := by
  let t := tensorRightLocalIso (R := X.sheaf.obj) U N e
  let q := nativeTensorInverseFrame M N U P e
  have hcomp : t.hom ≫ q.hom =
      ((SheafOfModules.overFunctor X.ringCatSheaf U).mapIso P).hom := by
    exact t.hom_inv_id_assoc _
  let z := (moduleTensorUnit N M).app (op V.left) (n ⊗ₜ[Γ(X, V.left)] m)
  have hval := congrArg (fun f : (moduleTensor N M).over U ⟶
      SheafOfModules.unit (X.ringCatSheaf.over U) =>
        (show Γ(X, V.left) from f.val.app (op V) z)) hcomp
  have ht := tensorRightLocalIso_tmul (R := X.sheaf.obj) U N e (op V) n m
  have hs := (q.hom.val.app (op V)).hom.map_smul
    (e.hom.val.app (op V) m) n
  exact hval.symm.trans ((congrArg (q.hom.val.app (op V)) ht).trans hs)

end Ladic
