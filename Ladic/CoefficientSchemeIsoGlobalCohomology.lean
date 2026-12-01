/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientSchemeIsoPullback
public import Ladic.CoefficientPushforwardGlobalCohomology
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! Direct image along a scheme isomorphism is an equivalence. Its
exactness and preservation of injectives are consequences, so the
derived global-sections comparison needs no supplied hypothesis. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Y : Scheme.{u}} (e : X ≅ Y)

instance largeCoefficientSchemeIsoPushforward_isEquivalence :
    (largeCoefficientPushforward L e.hom).IsEquivalence :=
  (largeCoefficientPullbackAdjunction L e.hom).isEquivalence_right_of_isEquivalence_left

instance largeCoefficientSchemeIsoPushforward_preservesHomology :
    (largeCoefficientPushforward L e.hom).PreservesHomology := by
  infer_instance

instance largeCoefficientSchemeIsoPushforward_preservesInjectiveObjects :
    (largeCoefficientPushforward L e.hom).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_isEquivalence

def largeCoefficientSchemeIsoGlobalCohomologyIso (degree : ℕ) :
    largeCoefficientPushforward L e.hom ⋙ largeCoefficientGlobalCohomology L Y degree ≅
      largeCoefficientGlobalCohomology L X degree :=
  coefficientPushforwardGlobalCohomologyIso L e.hom degree

end Ladic
