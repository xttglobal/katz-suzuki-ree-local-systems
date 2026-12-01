/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeZariskiUnitCohomologyPullback
public import Ladic.ExactFunctorExtensionPresentation
public import Ladic.SheafH1FiberTorsor
public import Ladic.ShortExactSheafFiberTranslation

/-! An injective-cokernel presentation of the Gm cohomological pullback.
The original extension is mapped by exact inverse image; only then is
its kernel mapped to the target structural multiplicative group. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) Ab.{u}) :=
  IsGrothendieckAbelian.hasExt _

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A morphism from the inverse-image extension to the target
injective-cokernel extension, extending the structural Gm map. -/
def nativeZariskiUnitPullbackExtensionMap :
    (injectiveCokernelSequence ((ringUnitsSheaf Y.sheaf))).map
        (nativeZariskiAbInverseImage f) ⟶
      injectiveCokernelSequence ((ringUnitsSheaf X.sheaf)) :=
  shortExactToInjectiveCokernel _
    ((injectiveCokernelSequence_shortExact ((ringUnitsSheaf Y.sheaf))).map_of_exact
      (nativeZariskiAbInverseImage f))
    ((ringUnitsSheaf X.sheaf)) (nativeZariskiUnitInverseImageMap f)

/-- The mapped presenting section before passing to the target injective
cokernel, normalized by the canonical integer-sheaf comparison. -/
def nativeZariskiUnitH1InverseImagePresentationMap
    (x : Sheaf.H.{u,u} ((ringUnitsSheaf Y.sheaf)) 1) :
    constantIntegerSheaf (J := Opens.grothendieckTopology X) ⟶
      (nativeZariskiAbInverseImage f).obj
        (cokernel (Injective.ι ((ringUnitsSheaf Y.sheaf)))) :=
  (nativeZariskiAbInverseImageIntegerIso f).inv ≫
    (nativeZariskiAbInverseImage f).map (sheafH1PresentationMap ((ringUnitsSheaf Y.sheaf)) x)

theorem nativeZariskiUnitH1InverseImagePresentationMap_boundary
    (x : Sheaf.H.{u,u} ((ringUnitsSheaf Y.sheaf)) 1) :
    (Ext.mk₀ (nativeZariskiUnitH1InverseImagePresentationMap f x)).comp
        ((injectiveCokernelSequence_shortExact ((ringUnitsSheaf Y.sheaf))).map_of_exact
          (nativeZariskiAbInverseImage f)).extClass (zero_add 1) =
      nativeZariskiCohomologyPullback f ((ringUnitsSheaf Y.sheaf)) 1 x := by
  exact (exactFunctor_presentation_boundary (nativeZariskiAbInverseImage f)
    (injectiveCokernelSequence ((ringUnitsSheaf Y.sheaf)))
    (injectiveCokernelSequence_shortExact ((ringUnitsSheaf Y.sheaf)))
    (sheafH1PresentationMap ((ringUnitsSheaf Y.sheaf)) x)
    (nativeZariskiAbInverseImageIntegerIso f).inv).trans
      (congrArg (fun z : Sheaf.H.{u,u} ((ringUnitsSheaf Y.sheaf)) 1 =>
        nativeZariskiCohomologyPullback f ((ringUnitsSheaf Y.sheaf)) 1 z)
        (sheafH1PresentationMap_boundary ((ringUnitsSheaf Y.sheaf)) x))

/-- A presentation in the fixed target extension of the cohomological
pullback, constructed before any torsor comparison. -/
def nativeZariskiUnitH1PullbackPresentationMap
    (x : Sheaf.H.{u,u} ((ringUnitsSheaf Y.sheaf)) 1) :
    constantIntegerSheaf (J := Opens.grothendieckTopology X) ⟶
      cokernel (Injective.ι ((ringUnitsSheaf X.sheaf))) :=
  nativeZariskiUnitH1InverseImagePresentationMap f x ≫ (nativeZariskiUnitPullbackExtensionMap f).τ₃

theorem nativeZariskiUnitH1PullbackPresentationMap_boundary
    (x : Sheaf.H.{u,u} ((ringUnitsSheaf Y.sheaf)) 1) :
    (Ext.mk₀ (nativeZariskiUnitH1PullbackPresentationMap f x)).comp
        (injectiveCokernelSequence_shortExact ((ringUnitsSheaf X.sheaf))).extClass
        (zero_add 1) = nativeZariskiUnitCohomologyPullback f 1 x := by
  exact (shortExact_presentation_boundary_naturality _ _
    ((injectiveCokernelSequence_shortExact ((ringUnitsSheaf Y.sheaf))).map_of_exact
      (nativeZariskiAbInverseImage f))
    (injectiveCokernelSequence_shortExact ((ringUnitsSheaf X.sheaf)))
    (nativeZariskiUnitH1InverseImagePresentationMap f x) (nativeZariskiUnitPullbackExtensionMap f)).trans
      (congrArg (fun z : Sheaf.H.{u,u}
          ((nativeZariskiAbInverseImage f).obj ((ringUnitsSheaf Y.sheaf))) 1 =>
        Sheaf.H.map.{u,u} (nativeZariskiUnitInverseImageMap f) 1 z)
        (nativeZariskiUnitH1InverseImagePresentationMap_boundary f x))

end Ladic
