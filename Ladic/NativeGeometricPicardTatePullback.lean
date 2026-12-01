/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleH1NativePicardNaturality
public import Ladic.NativeGeometricPicardLinear
public import Ladic.AdditiveTorsionTateMapLinear

/-! Naturality of the geometric Picard Tate comparison for the pullback
of line bundles. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

theorem proetaleHOneGeometricPicardTateLinearEquiv_pullback_apply
    (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]
    (x : additiveTorsionTate
      (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1) p) :
    proetaleHOneGeometricPicardTateLinearEquiv X p
        (additiveTorsionTateLinearMap (proetaleGmCohomologyPullback f 1) p x) =
      additiveTorsionTateLinearMap (nativeGeometricPicardPullbackHom f) p
        (proetaleHOneGeometricPicardTateLinearEquiv Y p x) := by
  apply Subtype.ext
  funext r
  apply Subtype.ext
  change proetaleHOneGeometricPicardAddEquiv X
      (proetaleGmCohomologyPullback f 1 (x.val r).val) =
    nativeGeometricPicardPullbackHom f
      (proetaleHOneGeometricPicardAddEquiv Y (x.val r).val)
  exact proetaleHOneGeometricPicardAddEquiv_pullback f (x.val r).val

/-- A commuting square of p-adic linear maps on every scheme. -/
theorem proetaleHOneGeometricPicardTateLinearEquiv_pullback
    (f : X ⟶ Y) (p : ℕ) [Fact p.Prime] :
    (proetaleHOneGeometricPicardTateLinearEquiv X p).toLinearMap.comp
        (additiveTorsionTateLinearMap (proetaleGmCohomologyPullback f 1) p) =
      (additiveTorsionTateLinearMap (nativeGeometricPicardPullbackHom f) p).comp
        (proetaleHOneGeometricPicardTateLinearEquiv Y p).toLinearMap := by
  apply LinearMap.ext
  exact proetaleHOneGeometricPicardTateLinearEquiv_pullback_apply f p

end Ladic
