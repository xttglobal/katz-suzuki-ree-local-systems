/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryFramePicardZero
import Ladic.NativeGeometricLineFrameTransition

/-! A frame transition extending to a chart gives a global frame after
changing the original chart frame by that unit. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativeGeometricPicardMk_zero_of_binary_transition_extension
    (X : Scheme.{u}) (M : NativeGeometricLine X)
    (U V : X.Opens) (cover : U ⊔ V = ⊤)
    (p : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op U))
    (q : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op V))
    (a : (ringUnitsSheaf X.sheaf).obj.obj (op U))
    (ha : (nativeGeometricLineFrameTorsor X M).difference
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map
        (homOfLE (inf_le_right : U ⊓ V ≤ V)).op q)
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map
        (homOfLE (inf_le_left : U ⊓ V ≤ U)).op p) =
      (ringUnitsSheaf X.sheaf).obj.map
        (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a) :
    nativeGeometricPicardMk X M = 0 := by
  let P := nativeGeometricLineFrameTorsor X M
  let F := ringUnitsSheaf X.sheaf
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  let p' := P.act (-a) p
  have hact : P.act (F.obj.map i.op a) (P.carrier.obj.map j.op q) =
      P.carrier.obj.map i.op p := by
    rw [← ha]
    exact P.difference_act _ _
  have hn : F.obj.map i.op (-a) = -(F.obj.map i.op a) :=
    (F.obj.map i.op).hom.map_neg a
  have he : P.carrier.obj.map i.op p' = P.carrier.obj.map j.op q := by
    change P.carrier.obj.map i.op (P.act (-a) p) = _
    exact (P.act_naturality i.op (-a) p).trans (by
      rw [hn, ← hact, ← P.add_act, neg_add_cancel, P.zero_act])
  exact nativeGeometricPicardMk_zero_of_binary_matching_frames X M U V cover p' q he

end Ladic
