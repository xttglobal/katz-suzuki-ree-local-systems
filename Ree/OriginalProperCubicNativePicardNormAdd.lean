/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicNativePicardNorm
import Ladic.NativeGeometricLineFrameTensorPairing
import Ladic.NativeSheafHOnePairingClass

/-! Tensor additivity of the original cubic Picard norm. The pairing of
direct-image source line frames is the original module tensor pairing
evaluated on inverse-image opens. Ext addition and the determinant
coefficient map prove the additive law. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
local instance originalCubicNormAddHasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) Ab.{0}) :=
  IsGrothendieckAbelian.hasExt _
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

def originalProperCubicDirectImageFrameTensorPairing
    (L M : NativeGeometricLine (properCubicScheme n s hs)) :
    AbelianSheafTorsor.Pairing
      (originalProperCubicDirectImageFrameTorsor n s hs L)
      (originalProperCubicDirectImageFrameTorsor n s hs M)
      (originalProperCubicDirectImageFrameTorsor n s hs
        (nativeGeometricLineTensor (properCubicScheme n s hs) L M)) := by
  let b := nativeGeometricLineFrameTensorPairing (properCubicScheme n s hs) L M
  exact {
    app := fun {U} => b.app (U := (Opens.map (originalProperCubicNormProjection n s hs).base).op.obj U)
    naturality := fun f x y => b.naturality
      ((Opens.map (originalProperCubicNormProjection n s hs).base).op.map f) x y
    equivariant := fun a c x y => b.equivariant a c x y }

theorem originalProperCubicDirectImageLineClass_tensor
    (L M : NativeGeometricLine (properCubicScheme n s hs)) :
    originalProperCubicDirectImageLineClass n s hs
      (nativeGeometricLineTensor (properCubicScheme n s hs) L M) =
        originalProperCubicDirectImageLineClass n s hs L +
          originalProperCubicDirectImageLineClass n s hs M :=
  nativeSheafHOneTorsorClass_pairing _ _ _ _
    (originalProperCubicDirectImageFrameTensorPairing n s hs L M)

theorem originalProperCubicNativeLineNorm_tensor
    (L M : NativeGeometricLine (properCubicScheme n s hs)) :
    originalProperCubicNativeLineNorm n s hs
      (nativeGeometricLineTensor (properCubicScheme n s hs) L M) =
        originalProperCubicNativeLineNorm n s hs L +
          originalProperCubicNativeLineNorm n s hs M := by
  unfold originalProperCubicNativeLineNorm
  rw [originalProperCubicDirectImageLineClass_tensor, map_add, map_add]

theorem originalProperCubicNativePicardNorm_add
    (L M : NativeGeometricPicard (properCubicScheme n s hs)) :
    originalProperCubicNativePicardNorm n s hs (L + M) =
      originalProperCubicNativePicardNorm n s hs L + originalProperCubicNativePicardNorm n s hs M := by
  refine Quotient.inductionOn₂ L M (fun A B => ?_)
  exact originalProperCubicNativeLineNorm_tensor n s hs A B

def originalProperCubicNativePicardNormAddHom :
    NativeGeometricPicard (properCubicScheme n s hs) →+
      NativeGeometricPicard (RationalBase.base (K := K)) :=
  AddMonoidHom.mk' (originalProperCubicNativePicardNorm n s hs)
    (originalProperCubicNativePicardNorm_add n s hs)

end Ree.InfinityChart
