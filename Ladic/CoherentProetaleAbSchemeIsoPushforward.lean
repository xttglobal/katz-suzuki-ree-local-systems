/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleAbInverseImage
public import Ladic.ProetaleAbInverseImageCoherence
public import Ladic.ProetaleBaseChangeComp
public import Ladic.CoefficientPullbackIdentity
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! Abelian direct image on the original small pro-etale sites is an
equivalence for a scheme isomorphism. Its inverse, exactness and
injective preservation are constructed from base-change maps. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y Z : Scheme.{u}}

def proetaleAbPushforward (f : X ⟶ Y) :
    Sheaf (ProEt.topology X) Ab.{u+1} ⥤ Sheaf (ProEt.topology Y) Ab.{u+1} :=
  (proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
    (ProEt.topology Y) (ProEt.topology X)

instance proetaleAbPushforward_additive (f : X ⟶ Y) :
    (proetaleAbPushforward f).Additive where
  map_add := by
    intro M N a b
    ext U x
    rfl

def coherentProetaleAbPushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    proetaleAbPushforward f ⋙ proetaleAbPushforward g ≅ proetaleAbPushforward (f ≫ g) :=
  Functor.sheafPushforwardContinuousComp' (proetaleBaseChangeCompIso f g).symm
    Ab.{u+1} (ProEt.topology Z) (ProEt.topology Y) (ProEt.topology X)

def proetaleAbPushforwardIdentityIso (X : Scheme.{u}) :
    proetaleAbPushforward (𝟙 X) ≅ 𝟭 (Sheaf (ProEt.topology X) Ab.{u+1}) :=
  Functor.sheafPushforwardContinuousId' (proetaleBaseChangeIdentityIso X)
    Ab.{u+1} (ProEt.topology X)

def proetaleAbSchemeIsoPushforwardEquivalence (e : X ≅ Y) :
    Sheaf (ProEt.topology X) Ab.{u+1} ≌ Sheaf (ProEt.topology Y) Ab.{u+1} :=
  CategoryTheory.Equivalence.mk (proetaleAbPushforward e.hom) (proetaleAbPushforward e.inv)
    (coherentProetaleAbPushforwardCompIso e.hom e.inv ≪≫
      eqToIso (congrArg proetaleAbPushforward e.hom_inv_id) ≪≫
      proetaleAbPushforwardIdentityIso X).symm
    (coherentProetaleAbPushforwardCompIso e.inv e.hom ≪≫
      eqToIso (congrArg proetaleAbPushforward e.inv_hom_id) ≪≫
      proetaleAbPushforwardIdentityIso Y)

instance proetaleAbSchemeIsoPushforward_isEquivalence (e : X ≅ Y) :
    (proetaleAbPushforward e.hom).IsEquivalence :=
  inferInstanceAs ((proetaleAbSchemeIsoPushforwardEquivalence e).functor.IsEquivalence)

instance proetaleAbSchemeIsoPushforward_preservesHomology (e : X ≅ Y) :
    (proetaleAbPushforward e.hom).PreservesHomology := by
  infer_instance

instance proetaleAbSchemeIsoPushforward_preservesInjectives (e : X ≅ Y) :
    (proetaleAbPushforward e.hom).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_isEquivalence

end Ladic
