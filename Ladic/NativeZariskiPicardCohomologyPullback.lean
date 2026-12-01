/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeZariskiPicardCohomologyGroup
import Ladic.NativeZariskiUnitH1PullbackTorsor
import Ladic.NativeZariskiTorsorAssociatedLinePullback
import Ladic.NativeGeometricPicardPullback

/-! The Ext-induced Zariski unit H1 pullback agrees with the preexisting
scheme-module pullback of Picard classes. A semilinear map of the H1
fibers constructs and proves the associated-line pullback isomorphism. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
local instance (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.hasExt _

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def nativeZariskiHOneAssociatedLinePullbackIso
    (x : Sheaf.H.{u,u} (ringUnitsSheaf Y.sheaf) 1) :
    (Scheme.Modules.pullback f).obj (nativeZariskiHOneAssociatedLine Y x) ≅
      nativeZariskiHOneAssociatedLine X (nativeZariskiUnitCohomologyPullback f 1 x) :=
  nativeZariskiTorsorAssociatedLinePullbackIso f _ _
    (nativeZariskiUnitH1PullbackTorsorMap f x)
    (nativeZariskiUnitH1PullbackTorsorMap_equivariant f x)

theorem nativeZariskiHOneGeometricPicardClass_pullback
    (x : Sheaf.H.{u,u} (ringUnitsSheaf Y.sheaf) 1) :
    nativeGeometricPicardPullback f (nativeZariskiHOneGeometricPicardClass Y x) =
      nativeZariskiHOneGeometricPicardClass X (nativeZariskiUnitCohomologyPullback f 1 x) :=
  Quotient.sound ⟨nativeZariskiHOneAssociatedLinePullbackIso f x⟩

theorem nativeZariskiHOneGeometricPicardAddEquiv_pullback
    (x : Sheaf.H.{u,u} (ringUnitsSheaf Y.sheaf) 1) :
    nativeGeometricPicardPullback f (nativeZariskiHOneGeometricPicardAddEquiv Y x) =
      nativeZariskiHOneGeometricPicardAddEquiv X
        (nativeZariskiUnitCohomologyPullback f 1 x) :=
  nativeZariskiHOneGeometricPicardClass_pullback f x

theorem nativeZariskiHOneAssociatedLine_pullback_trivial_iff
    (x : Sheaf.H.{u,u} (ringUnitsSheaf Y.sheaf) 1) :
    Nonempty ((Scheme.Modules.pullback f).obj (nativeZariskiHOneAssociatedLine Y x) ≅
      SheafOfModules.unit X.ringCatSheaf) ↔
        nativeZariskiUnitCohomologyPullback f 1 x = 0 := by
  constructor
  · rintro ⟨e⟩
    exact (nativeZariskiHOneAssociatedLine_trivial_iff X _).mp
      ⟨(nativeZariskiHOneAssociatedLinePullbackIso f x).symm ≪≫ e⟩
  · intro hx
    obtain ⟨e⟩ := (nativeZariskiHOneAssociatedLine_trivial_iff X _).mpr hx
    exact ⟨nativeZariskiHOneAssociatedLinePullbackIso f x ≪≫ e⟩

end Ladic
