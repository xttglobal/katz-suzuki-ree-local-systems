/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLineFrameTransition
import Ladic.ModuleLineFrameIsoMap

/-! Module isomorphisms preserve the structural-unit frame differences,
including for a specified tensor-power trivialization. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativeGeometricFrameIsoDifference (X : Scheme.{u})
    (M N : NativeGeometricLine X) (e : M.val ≅ N.val) (U : X.Opens)
    (p q : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op U)) :
    (nativeGeometricLineFrameTorsor X N).difference
      ((moduleLineFrameIsoMap X.sheaf e).hom.app (op U) p)
      ((moduleLineFrameIsoMap X.sheaf e).hom.app (op U) q) =
    (nativeGeometricLineFrameTorsor X M).difference p q := by
  let P := nativeGeometricLineFrameTorsor X M
  let Q := nativeGeometricLineFrameTorsor X N
  let a := P.difference p q
  apply Q.difference_eq
  change moduleFrameUnitAction X.sheaf N.val (op U)
      (a : Additive ((Γ(X, U))ˣ)).toMul
      ((moduleLineFrameIsoMap X.sheaf e).hom.app (op U) p) = _
  exact (moduleLineFrameIsoMap_equivariant X.sheaf e (op U)
    (a : Additive ((Γ(X, U))ˣ)).toMul p).symm.trans
    (congrArg ((moduleLineFrameIsoMap X.sheaf e).hom.app (op U))
      (P.difference_act p q))

end Ladic
