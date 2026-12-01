/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmCohomologyPullback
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
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A morphism from the inverse-image extension to the target
injective-cokernel extension, extending the structural Gm map. -/
def proetaleGmPullbackExtensionMap :
    (injectiveCokernelSequence (largeProetaleMultiplicativeGroup Y)).map
        (proetaleAbInverseImage f) ⟶
      injectiveCokernelSequence (largeProetaleMultiplicativeGroup X) :=
  shortExactToInjectiveCokernel _
    ((injectiveCokernelSequence_shortExact (largeProetaleMultiplicativeGroup Y)).map_of_exact
      (proetaleAbInverseImage f))
    (largeProetaleMultiplicativeGroup X) (proetaleGmInverseImageMap f)

/-- The mapped presenting section before passing to the target injective
cokernel, normalized by the canonical integer-sheaf comparison. -/
def proetaleGmH1InverseImagePresentationMap
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1) :
    constantIntegerSheaf (J := ProEt.topology X) ⟶
      (proetaleAbInverseImage f).obj
        (cokernel (Injective.ι (largeProetaleMultiplicativeGroup Y))) :=
  (proetaleAbInverseImageIntegerIso f).inv ≫
    (proetaleAbInverseImage f).map (sheafH1PresentationMap (largeProetaleMultiplicativeGroup Y) x)

theorem proetaleGmH1InverseImagePresentationMap_boundary
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1) :
    (Ext.mk₀ (proetaleGmH1InverseImagePresentationMap f x)).comp
        ((injectiveCokernelSequence_shortExact (largeProetaleMultiplicativeGroup Y)).map_of_exact
          (proetaleAbInverseImage f)).extClass (zero_add 1) =
      proetaleCohomologyPullback f (largeProetaleMultiplicativeGroup Y) 1 x := by
  exact (exactFunctor_presentation_boundary (proetaleAbInverseImage f)
    (injectiveCokernelSequence (largeProetaleMultiplicativeGroup Y))
    (injectiveCokernelSequence_shortExact (largeProetaleMultiplicativeGroup Y))
    (sheafH1PresentationMap (largeProetaleMultiplicativeGroup Y) x)
    (proetaleAbInverseImageIntegerIso f).inv).trans
      (congrArg (fun z : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1 =>
        proetaleCohomologyPullback f (largeProetaleMultiplicativeGroup Y) 1 z)
        (sheafH1PresentationMap_boundary (largeProetaleMultiplicativeGroup Y) x))

/-- A presentation in the fixed target extension of the cohomological
pullback, constructed before any torsor comparison. -/
def proetaleGmH1PullbackPresentationMap
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1) :
    constantIntegerSheaf (J := ProEt.topology X) ⟶
      cokernel (Injective.ι (largeProetaleMultiplicativeGroup X)) :=
  proetaleGmH1InverseImagePresentationMap f x ≫ (proetaleGmPullbackExtensionMap f).τ₃

theorem proetaleGmH1PullbackPresentationMap_boundary
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1) :
    (Ext.mk₀ (proetaleGmH1PullbackPresentationMap f x)).comp
        (injectiveCokernelSequence_shortExact (largeProetaleMultiplicativeGroup X)).extClass
        (zero_add 1) = proetaleGmCohomologyPullback f 1 x := by
  exact (shortExact_presentation_boundary_naturality _ _
    ((injectiveCokernelSequence_shortExact (largeProetaleMultiplicativeGroup Y)).map_of_exact
      (proetaleAbInverseImage f))
    (injectiveCokernelSequence_shortExact (largeProetaleMultiplicativeGroup X))
    (proetaleGmH1InverseImagePresentationMap f x) (proetaleGmPullbackExtensionMap f)).trans
      (congrArg (fun z : Sheaf.H.{u+1,u+1}
          ((proetaleAbInverseImage f).obj (largeProetaleMultiplicativeGroup Y)) 1 =>
        Sheaf.H.map.{u+1,u+1} (proetaleGmInverseImageMap f) 1 z)
        (proetaleGmH1InverseImagePresentationMap_boundary f x))

end Ladic
