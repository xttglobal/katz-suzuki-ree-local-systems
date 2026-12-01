/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGeometricPicardPullbackAdd
public import Ladic.NativeGeometricPicardRepresentative
public import Ladic.ProetaleGmH1PullbackTorsor
public import Ladic.GmTorsorZariskiPullbackIso

/-! Naturality of the H¹(Gm) classification for the Picard pullback. The
isomorphism is the transpose of the torsor-induced map and is proved on
local frames. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1)

/-- A module pullback isomorphism for the Ext class pullback. Neither
side is defined by transporting a Picard class. -/
def proetaleH1NativeLinePullbackIso :
    (Scheme.Modules.pullback f).obj (nativeGeometricLineOfHOne Y x).val ≅
      (nativeGeometricLineOfHOne X (proetaleGmCohomologyPullback f 1 x)).val :=
  (Scheme.Modules.pullback f).mapIso (eqToIso (nativeGeometricLineOfHOne_val Y x)) ≪≫
    gmTorsorZariskiPullbackIso f
      (proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x)
      (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X)
        (proetaleGmCohomologyPullback f 1 x))
      (proetaleGmH1PullbackTorsorMap f x)
      (proetaleGmH1PullbackTorsorMap_equivariant f x) ≪≫
    eqToIso (nativeGeometricLineOfHOne_val X (proetaleGmCohomologyPullback f 1 x)).symm

/-- Ext pullback agrees with line-bundle pullback under the proved H¹(Gm)
classification on arbitrary schemes. -/
theorem proetaleHOneGeometricPicardClass_pullback :
    proetaleHOneGeometricPicardClass X (proetaleGmCohomologyPullback f 1 x) =
      nativeGeometricPicardPullback f (proetaleHOneGeometricPicardClass Y x) :=
  Quotient.sound ⟨(proetaleH1NativeLinePullbackIso f x).symm⟩

theorem proetaleHOneGeometricPicardAddEquiv_pullback :
    proetaleHOneGeometricPicardAddEquiv X (proetaleGmCohomologyPullback f 1 x) =
      nativeGeometricPicardPullbackHom f (proetaleHOneGeometricPicardAddEquiv Y x) :=
  proetaleHOneGeometricPicardClass_pullback f x

end Ladic
