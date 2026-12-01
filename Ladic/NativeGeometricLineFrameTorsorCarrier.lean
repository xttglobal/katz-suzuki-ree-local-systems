/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLineFrameClass

/-! The frame torsor has the original module frame sheaf as carrier,
including its original restriction maps. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme) (M : NativeGeometricLine X)

theorem nativeGeometricLineFrameTorsor_carrier :
    (nativeGeometricLineFrameTorsor X M).carrier = moduleLineFrameSheaf X.sheaf M.val := rfl

theorem nativeGeometricLineFrameTorsor_restrict {A B : X.Opens} (i : A ⟶ B)
    (p : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op B)) :
    (nativeGeometricLineFrameTorsor X M).carrier.obj.map i.op p =
      (moduleLineFrameSheaf X.sheaf M.val).obj.map i.op p := rfl

end Ladic
