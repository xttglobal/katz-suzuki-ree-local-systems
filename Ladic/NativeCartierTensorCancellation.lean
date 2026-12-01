/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CartierNativeGeometricLine

/-! A tensor trivialization identifies a geometric line with the
retained inverse of the Cartier ideal. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}}

theorem nativeCartierTensorCancellation_picard (D : EffectiveCartierDivisorData X)
    (M : NativeGeometricLine X)
    (h : Nonempty (moduleTensor (R := X.sheaf.obj)
      (idealSheafModule D.idealSheaf) M.val ≅ SheafOfModules.unit X.ringCatSheaf)) :
    nativeGeometricPicardMk X M = -nativeGeometricPicardMk X (effectiveCartierNativeLine D) := by
  have hs := (nativeGeometricPicardMk_eq_iff X
    (nativeGeometricLineTensor X (effectiveCartierNativeLine D) M)
    (nativeGeometricLineUnit X)).mpr h
  change nativeGeometricPicardMk X (effectiveCartierNativeLine D) +
    nativeGeometricPicardMk X M = 0 at hs
  rw [add_comm] at hs
  exact add_eq_zero_iff_eq_neg.mp hs

def nativeCartierTensorCancellationIso (D : EffectiveCartierDivisorData X)
    (M : NativeGeometricLine X)
    (h : Nonempty (moduleTensor (R := X.sheaf.obj)
      (idealSheafModule D.idealSheaf) M.val ≅ SheafOfModules.unit X.ringCatSheaf)) :
    M.val ≅ (effectiveCartierInverseLine D).val :=
  Classical.choice ((nativeGeometricPicardMk_eq_iff X M
    (effectiveCartierInverseLine D)).mp (by
      rw [effectiveCartierInverseLine_picard]
      exact nativeCartierTensorCancellation_picard D M h))

end Ladic
