/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientSchemeIsoGlobalCohomology
import Ladic.ScalarExtensionCommutingSquareUnits

noncomputable section
namespace Suzuki
open CategoryTheory AlgebraicGeometry Ladic

/-- Descent along a geometric point is the pullback composition isomorphism
for an automorphism over its image. Adjunction then acts on sections. -/
private def geometricPointForwardNat {P S : Scheme} (L : Type) [Field L]
    [TopologicalSpace L] [IsTopologicalRing L] (b : P ⟶ S) (g : P ⟶ P)
    (hg : g ≫ b = b) :
    largeCoefficientPullback L b ⟶ largeCoefficientPullback L b ⋙ largeCoefficientPushforward L g :=
  let B := largeCoefficientPullback L b
  let D := largeCoefficientPushforward L g
  let e := largeCoefficientPullbackCompIso L g b ≪≫
    eqToIso (congrArg (largeCoefficientPullback L) hg)
  Functor.whiskerLeft B (largeCoefficientPullbackAdjunction L g).unit ≫
    Functor.whiskerRight e.hom D

def pointSections {P S : Scheme} (L : Type) [Field L]
    [TopologicalSpace L] [IsTopologicalRing L] (b : P ⟶ S) :=
  largeCoefficientPullback L b ⋙ largeCoefficientGlobalSections L P

def pointSectionsAction {P S : Scheme} (L : Type) [Field L]
    [TopologicalSpace L] [IsTopologicalRing L] (b : P ⟶ S) (g : P ⟶ P) (hg : g ≫ b = b) :
    pointSections L b ⟶ pointSections L b :=
  Functor.whiskerRight (geometricPointForwardNat L b g hg) _ ≫
    Functor.whiskerLeft _ (largeCoefficientPushforwardGlobalSectionsIso L g).hom

end Suzuki
