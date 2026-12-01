/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeAffineRingPicardModuleClass
import Ladic.AffineH1PicardNaturality
import Ladic.ProetaleH1NativePicardNaturality

/-! The ring-Picard/native-line equivalence is natural under the ring base
change and native scheme pullback. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S : Type} [CommRing R] [CommRing S]

theorem nativeAffineRingPicardEquiv_pullback (f : R →+* S)
    (p : Additive (CommRing.Pic R)) :
    nativeAffineRingPicardEquiv S
      (Additive.ofMul (CommRing.Pic.mapRingHom f p.toMul)) =
      nativeGeometricPicardPullbackHom (Spec.map (CommRingCat.ofHom f))
        (nativeAffineRingPicardEquiv R p) := by
  let x := (affineH1PicardEquiv R).symm p
  have hx : affineH1PicardEquiv R x = p := (affineH1PicardEquiv R).apply_symm_apply p
  have hn : affineH1PicardEquiv S
      (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom f)) 1 x) =
      Additive.ofMul (CommRing.Pic.mapRingHom f p.toMul) :=
    (affineH1PicardEquiv_naturality R S f x).trans
      (congrArg (fun q : Additive (CommRing.Pic R) =>
        Additive.ofMul (CommRing.Pic.mapRingHom f q.toMul)) hx)
  have hc : (affineH1PicardEquiv S).symm
      (Additive.ofMul (CommRing.Pic.mapRingHom f p.toMul)) =
      proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom f)) 1 x :=
    (congrArg (affineH1PicardEquiv S).symm hn).symm.trans
      ((affineH1PicardEquiv S).symm_apply_apply _)
  change proetaleHOneGeometricPicardAddEquiv (Spec (.of S))
      ((affineH1PicardEquiv S).symm
        (Additive.ofMul (CommRing.Pic.mapRingHom f p.toMul))) =
    nativeGeometricPicardPullbackHom (Spec.map (CommRingCat.ofHom f))
      (proetaleHOneGeometricPicardAddEquiv (Spec (.of R)) x)
  exact (congrArg (proetaleHOneGeometricPicardAddEquiv (Spec (.of S))) hc).trans
    (proetaleHOneGeometricPicardAddEquiv_pullback (Spec.map (CommRingCat.ofHom f)) x)

end Ladic
