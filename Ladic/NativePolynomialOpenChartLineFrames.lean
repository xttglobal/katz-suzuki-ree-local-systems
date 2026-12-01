/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeAffineGCDPicardTriviality
import Ladic.NativeGeometricPicardPullback
import Ladic.NativeOpenImmersionPullbackFrameOnRange
import Ree.ReeRationalBase

/-! Frames on polynomial open charts, including both charts of the
original reciprocal-chart rational base. Frames are constructed from
affine line algebraization and the open-immersion pullback/restriction
comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativePolynomialOpenChartGeometricLine_has_frame
    (K : Type u) [Field K] {X : Scheme.{u}}
    (i : Spec (CommRingCat.of (Polynomial K)) ⟶ X) [IsOpenImmersion i]
    (M : NativeGeometricLine X) :
    Nonempty ((moduleLineFrameSheaf X.sheaf M.val).obj.obj (op i.opensRange)) := by
  obtain ⟨e⟩ := nativeAffinePolynomialGeometricLine_trivial K
    (nativeGeometricLinePullback i M)
  exact ⟨nativeModuleFrameOnRangeOfPullback i M.val e⟩

end Ladic
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry Opposite
variable {K : Type} [Field K] [CharP K 3]

def nativeRationalBaseAffineLineFrame (M : NativeGeometricLine (base (K := K))) :
    (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op affine.opensRange) :=
  Classical.choice (nativePolynomialOpenChartGeometricLine_has_frame K affine M)

def nativeRationalBaseInfinityLineFrame (M : NativeGeometricLine (base (K := K))) :
    (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op infinity.opensRange) :=
  Classical.choice (nativePolynomialOpenChartGeometricLine_has_frame K infinity M)

end Ree.InfinityChart.RationalBase
