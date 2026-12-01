/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicDirectImageFrameTorsor
import Ree.OriginalProperCubicNativeUnitSheafNorm

/-! The original proper cubic Picard norm. Its source class is the
direct image of the line-frame torsor; the coefficient map is the
checked globally glued determinant unit norm. Frame maps for line
isomorphisms prove descent to the Picard isomorphism quotient. Tensor
additivity is a subsequent theorem. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
local instance originalCubicNormHasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) Ab.{0}) :=
  IsGrothendieckAbelian.hasExt _
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

def originalProperCubicDirectImageFrameIsoHom
    (L M : NativeGeometricLine (properCubicScheme n s hs)) (e : L.val ≅ M.val) :
    AbelianSheafTorsor.Hom
      (originalProperCubicDirectImageFrameTorsor n s hs L)
      (originalProperCubicDirectImageFrameTorsor n s hs M) where
  hom := (TopCat.Sheaf.pushforward (Type)
    (originalProperCubicNormProjection n s hs).base).map
      (moduleLineFrameIsoMap (properCubicScheme n s hs).sheaf e)
  equivariant {_} a x := moduleLineFrameIsoMap_equivariant
    (properCubicScheme n s hs).sheaf e _ a.toMul x

def originalProperCubicDirectImageLineClass
    (L : NativeGeometricLine (properCubicScheme n s hs)) :
    Sheaf.H (nativeSchemeUnitPushforward (originalProperCubicNormProjection n s hs)) 1 :=
  nativeSheafHOneTorsorClass
    (nativeSchemeUnitPushforward (originalProperCubicNormProjection n s hs))
    (originalProperCubicDirectImageFrameTorsor n s hs L)

def originalProperCubicNativeLineNorm
    (L : NativeGeometricLine (properCubicScheme n s hs)) :
    NativeGeometricPicard (RationalBase.base (K := K)) :=
  nativeZariskiHOneGeometricPicardAddEquiv (RationalBase.base (K := K))
    (Sheaf.H.map (originalProperCubicNativeUnitSheafNorm n s hs) 1
      (originalProperCubicDirectImageLineClass n s hs L))

theorem originalProperCubicNativeLineNorm_iso
    (L M : NativeGeometricLine (properCubicScheme n s hs)) (e : L.val ≅ M.val) :
    originalProperCubicNativeLineNorm n s hs L =
      originalProperCubicNativeLineNorm n s hs M := by
  have h : originalProperCubicDirectImageLineClass n s hs L =
      originalProperCubicDirectImageLineClass n s hs M :=
    nativeSheafHOneTorsorClass_eq_of_equivariant _
      (originalProperCubicDirectImageFrameIsoHom n s hs L M e)
  exact congrArg (fun x => nativeZariskiHOneGeometricPicardAddEquiv
    (RationalBase.base (K := K))
      (Sheaf.H.map (originalProperCubicNativeUnitSheafNorm n s hs) 1 x)) h

def originalProperCubicNativePicardNorm :
    NativeGeometricPicard (properCubicScheme n s hs) →
      NativeGeometricPicard (RationalBase.base (K := K)) :=
  Quotient.lift (originalProperCubicNativeLineNorm n s hs)
    (fun L M h => originalProperCubicNativeLineNorm_iso n s hs L M h.some)

theorem originalProperCubicNativePicardNorm_mk
    (L : NativeGeometricLine (properCubicScheme n s hs)) :
    originalProperCubicNativePicardNorm n s hs
      (nativeGeometricPicardMk (properCubicScheme n s hs) L) =
        nativeZariskiHOneGeometricPicardAddEquiv (RationalBase.base (K := K))
          (Sheaf.H.map (originalProperCubicNativeUnitSheafNorm n s hs) 1
            (originalProperCubicDirectImageLineClass n s hs L)) := rfl

end Ree.InfinityChart
