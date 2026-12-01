/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RelativeCompactificationCohomology
public import Ladic.CoefficientHigherOpenBaseChange

@[expose] public section

/-! Open base change for cohomology in compatible specified compactifications. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
variable {X S X' S' : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ S) (f' : X' ⟶ S')
  (c : ProetaleCompactification f) (c' : ProetaleCompactification f')
  (uS : S' ⟶ S) (uX : X' ⟶ X) (uC : c'.ambient ⟶ c.ambient)
  [IsOpenImmersion uS] [IsOpenImmersion uC]
  (hC : IsPullback c'.structureMap uC uS c.structureMap)
  (hX : IsPullback uX c'.inclusion c.inclusion uC)

noncomputable def relativeCompactificationOpenBaseChangeIso (n : ℕ) :
    relativeCompactificationCohomologyFunctor K f c n ⋙ largeCoefficientPullback K uS ≅
      largeCoefficientPullback K uX ⋙ relativeCompactificationCohomologyFunctor K f' c' n :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (largeCoefficientHigherOpenBaseChangeIso K c'.structureMap uC uS c.structureMap hC n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (largeCoefficientOpenExtensionBaseChangeIso K uX c'.inclusion c.inclusion uC hX) _ ≪≫
    Functor.associator _ _ _

end Ladic
