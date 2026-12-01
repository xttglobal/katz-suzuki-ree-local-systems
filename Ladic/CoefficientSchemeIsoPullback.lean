/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenComposition
public import Ladic.CoefficientPullbackIdentity
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Coefficient inverse image along a scheme isomorphism is an
equivalence. Both inverse comparisons are constructed from geometric
composition and identity. Mathlib's equivalence constructor adjointifies
these maps. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {X Y : Scheme.{u}} (e : X ≅ Y)

def largeCoefficientSchemeIsoPullbackEquivalence :
    SheafOfModules.{u+1} (largeCoefficientRing Y K) ≌
      SheafOfModules.{u+1} (largeCoefficientRing X K) :=
  CategoryTheory.Equivalence.mk (largeCoefficientPullback K e.hom) (largeCoefficientPullback K e.inv)
    (largeCoefficientPullbackCompIso K e.inv e.hom ≪≫
      eqToIso (congrArg (largeCoefficientPullback K) e.inv_hom_id) ≪≫
      largeCoefficientPullbackIdentityIso Y K).symm
    (largeCoefficientPullbackCompIso K e.hom e.inv ≪≫
      eqToIso (congrArg (largeCoefficientPullback K) e.hom_inv_id) ≪≫
      largeCoefficientPullbackIdentityIso X K)

instance largeCoefficientSchemeIsoPullback_isEquivalence :
    (largeCoefficientPullback K e.hom).IsEquivalence :=
  inferInstanceAs ((largeCoefficientSchemeIsoPullbackEquivalence K e).functor.IsEquivalence)

instance largeCoefficientSchemeIsoOpenExtension_counit_isIso :
    IsIso (largeCoefficientOpenExtensionPullbackAdjunction K e.hom).counit :=
  Adjunction.counit_isIso_of_R_fully_faithful
    (largeCoefficientOpenExtensionPullbackAdjunction K e.hom)

end Ladic
