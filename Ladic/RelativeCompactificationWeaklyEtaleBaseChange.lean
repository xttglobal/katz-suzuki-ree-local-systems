/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RelativeCompactificationCohomology
public import Ladic.WeaklyEtaleCoefficientHigherBaseChange
public import Ladic.CoefficientCartesianOpenBaseChange

/-! Weakly etale base change for the cohomology of compatible specified
compactifications. The higher-direct-image exchange uses the constructed
slice extension and its proved preservation of injectives. The two squares
retain the original inclusions and structure maps. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
variable {X S X' S' : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ S) (f' : X' ⟶ S')
  (c : ProetaleCompactification f) (c' : ProetaleCompactification f')
  (uS : S' ⟶ S) (uX : X' ⟶ X) (uC : c'.ambient ⟶ c.ambient)
  [WeaklyEtale uS] [WeaklyEtale uC]
  (hC : IsPullback c'.structureMap uC uS c.structureMap)
  (hX : IsPullback uX c'.inclusion c.inclusion uC)

def relativeCompactificationWeaklyEtaleBaseChangeIso (n : ℕ) :
    relativeCompactificationCohomologyFunctor K f c n ⋙ largeCoefficientPullback K uS ≅
      largeCoefficientPullback K uX ⋙ relativeCompactificationCohomologyFunctor K f' c' n :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (largeCoefficientHigherWeaklyEtaleBaseChangeIso K
        c'.structureMap uC uS c.structureMap hC n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (largeCoefficientOpenExtensionBaseChangeIso K uX c'.inclusion c.inclusion uC hX) _ ≪≫
    Functor.associator _ _ _

end Ladic
