/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLineFrameClass
import Ladic.ModuleTensorFramePairing

/-! The frames of original geometric lines pair by the sheaf tensor.
Their original carriers and structural-unit actions are retained,
independently of cover choices. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

def nativeGeometricLineFrameTensorPairing (X : Scheme.{u})
    (L M : NativeGeometricLine X) : AbelianSheafTorsor.Pairing
      (nativeGeometricLineFrameTorsor X L) (nativeGeometricLineFrameTorsor X M)
      (nativeGeometricLineFrameTorsor X (nativeGeometricLineTensor X L M)) where
  app {U} x y := moduleTensorLineFrame X.sheaf L.val M.val U.unop x y
  naturality f x y := moduleTensorLineFrame_restrict X.sheaf L.val M.val f.unop x y
  equivariant {U} a b x y := moduleTensorLineFrame_unitAction X.sheaf L.val M.val U.unop
    ((a : Additive ((X.sheaf.obj.obj U)ˣ)).toMul)
    ((b : Additive ((X.sheaf.obj.obj U)ˣ)).toMul) x y

end Ladic
