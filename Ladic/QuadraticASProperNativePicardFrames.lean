/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperCurve
import Ladic.NativeSchemeOpenChartUnitNormSections
import Ladic.NativeFiniteChartLineBaseOpenFrames
import Ladic.NativeGeometricLineFrameClass
import Ladic.NativeContinuousTorsorDirectImage
import Ladic.NativeContinuousTorsorDirectImageHomLift
import Ladic.NativeSheafHOneTorsorClassComparison
import Ladic.NativeGeometricLineFrameTensorPairing
import Ladic.NativeSheafHOnePairingClass

/- Every line on the proper Gaussian curve has locally nonempty pushed
frames over the quadratic rational quotient. Its direct-image H¹ class
is additive and faithful. These are the cohomological maps used by the
Picard norm argument. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
local instance gaussianPicardFrameHasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) Ab.{0}) :=
  IsGrothendieckAbelian.hasExt _
variable {K : Type} [Field K] [CharP K 3]

theorem line_frameBaseNeighborhood (L : NativeGeometricLine (curve (K := K)))
    (y : RationalBase.base (K := K)) :
    ∃ W : (RationalBase.base (K := K)).Opens, y ∈ W ∧
      Nonempty ((moduleLineFrameSheaf (curve (K := K)).sheaf L.val).obj.obj
        (op (projection (K := K) ⁻¹ᵁ W))) := by
  rcases RationalBase.covered y with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨a, ha, ht⟩ := nativeFiniteChartLine_baseOpenFrameSection
      (K[X]) (AffineAlgebra K) projection RationalBase.affine affineInclusion
      projection_affine_cartesian.flip L x.asIdeal
    exact ⟨RationalBase.affine ''ᵁ PrimeSpectrum.basicOpen a, ⟨x, ha, rfl⟩, ht⟩
  · obtain ⟨a, ha, ht⟩ := nativeFiniteChartLine_baseOpenFrameSection
      (K[X]) (InfinityAlgebra K) projection RationalBase.infinity infinityInclusion
      projection_infinity_cartesian.flip L x.asIdeal
    exact ⟨RationalBase.infinity ''ᵁ PrimeSpectrum.basicOpen a, ⟨x, ha, rfl⟩, ht⟩

theorem directImageFrame_locallyNonempty (L : NativeGeometricLine (curve (K := K)))
    (U : (RationalBase.base (K := K)).Opens) :
    sheafSectionsSieve ((TopCat.Sheaf.pushforward (Type) (projection (K := K)).base).obj
      (moduleLineFrameSheaf (curve (K := K)).sheaf L.val)) U ∈
        Opens.grothendieckTopology (RationalBase.base (K := K)) U := by
  intro y hy
  obtain ⟨W, hyW, ⟨t⟩⟩ := line_frameBaseNeighborhood L y
  let V := U ⊓ W
  let F := moduleLineFrameSheaf (curve (K := K)).sheaf L.val
  refine ⟨V, homOfLE inf_le_left, ?_, ⟨hy, hyW⟩⟩
  exact ⟨F.obj.map (homOfLE ((projection (K := K)).preimage_mono
    (show V ≤ W from inf_le_right))).op t⟩

def directImageFrameTorsor (L : NativeGeometricLine (curve (K := K))) :
    AbelianSheafTorsor (nativeSchemeUnitPushforward (projection (K := K))) :=
  nativeContinuousTorsorDirectImage (projection (K := K)).base
    (ringUnitsSheaf (curve (K := K)).sheaf) (nativeGeometricLineFrameTorsor (curve (K := K)) L)
    (directImageFrame_locallyNonempty L)

def directImageLineClass (L : NativeGeometricLine (curve (K := K))) :
    Sheaf.H (nativeSchemeUnitPushforward (projection (K := K))) 1 :=
  nativeSheafHOneTorsorClass (nativeSchemeUnitPushforward (projection (K := K)))
    (directImageFrameTorsor L)

def directImageFrameIsoHom (L M : NativeGeometricLine (curve (K := K))) (e : L.val ≅ M.val) :
    AbelianSheafTorsor.Hom (directImageFrameTorsor L) (directImageFrameTorsor M) where
  hom := (TopCat.Sheaf.pushforward (Type) (projection (K := K)).base).map
    (moduleLineFrameIsoMap (curve (K := K)).sheaf e)
  equivariant {_} a x := moduleLineFrameIsoMap_equivariant (curve (K := K)).sheaf e _ a.toMul x

theorem directImageLineClass_picardFaithful (L M : NativeGeometricLine (curve (K := K)))
    (h : directImageLineClass L = directImageLineClass M) :
    nativeGeometricPicardMk (curve (K := K)) L = nativeGeometricPicardMk (curve (K := K)) M := by
  let e := nativeContinuousTorsorDirectImageHomLift (projection (K := K)).base
    (nativeGeometricLineFrameTorsor (curve (K := K)) L)
    (nativeGeometricLineFrameTorsor (curve (K := K)) M)
    (directImageFrame_locallyNonempty L) (directImageFrame_locallyNonempty M)
    (nativeSheafHOneTorsorClassEqualityHom (nativeSchemeUnitPushforward (projection (K := K)))
      (directImageFrameTorsor L) (directImageFrameTorsor M) h)
  have hc := nativeSheafHOneTorsorClass_eq_of_equivariant (ringUnitsSheaf (curve (K := K)).sheaf) e
  exact (nativeGeometricLineFrameTorsor_picardClass (curve (K := K)) L).symm.trans
    ((congrArg (nativeZariskiHOneGeometricPicardAddEquiv (curve (K := K))) hc).trans
      (nativeGeometricLineFrameTorsor_picardClass (curve (K := K)) M))

def directImageFrameTensorPairing (L M : NativeGeometricLine (curve (K := K))) :
    AbelianSheafTorsor.Pairing (directImageFrameTorsor L) (directImageFrameTorsor M)
      (directImageFrameTorsor (nativeGeometricLineTensor (curve (K := K)) L M)) := by
  let b := nativeGeometricLineFrameTensorPairing (curve (K := K)) L M
  exact {
    app := fun {U} => b.app (U := (Opens.map (projection (K := K)).base).op.obj U)
    naturality := fun f x y => b.naturality ((Opens.map (projection (K := K)).base).op.map f) x y
    equivariant := fun a c x y => b.equivariant a c x y }

theorem directImageLineClass_tensor (L M : NativeGeometricLine (curve (K := K))) :
    directImageLineClass (nativeGeometricLineTensor (curve (K := K)) L M) =
      directImageLineClass L + directImageLineClass M :=
  nativeSheafHOneTorsorClass_pairing _ _ _ _ (directImageFrameTensorPairing L M)

def directImagePicardClass : NativeGeometricPicard (curve (K := K)) →
    Sheaf.H (nativeSchemeUnitPushforward (projection (K := K))) 1 :=
  Quotient.lift directImageLineClass (fun L M h => nativeSheafHOneTorsorClass_eq_of_equivariant
    (nativeSchemeUnitPushforward (projection (K := K))) (directImageFrameIsoHom L M h.some))

def directImagePicardClassAddHom : NativeGeometricPicard (curve (K := K)) →+
    Sheaf.H (nativeSchemeUnitPushforward (projection (K := K))) 1 :=
  AddMonoidHom.mk' directImagePicardClass (by
    intro x y
    refine Quotient.inductionOn₂ x y (fun L M => ?_)
    exact directImageLineClass_tensor L M)

theorem directImagePicardClass_injective : Function.Injective (directImagePicardClass (K := K)) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun L M h => ?_)
  exact directImageLineClass_picardFaithful L M h

end Ladic.GaussianProper
