/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleAbInverseImage
public import Ladic.ProetaleBaseChangeComp
public import Ladic.AdjunctionComparisonMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-! Canonical comparison isomorphisms for abelian inverse image under
identity and composition of arbitrary scheme morphisms. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The first projection identifies base change along the identity with
the identity on the small pro-etale site. -/
def proetaleBaseChangeIdIso (X : Scheme.{u}) :
    proetaleBaseChange (𝟙 X) ≅ 𝟭 X.ProEt :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (asIso (pullback.fst U.hom (𝟙 X)))
      (by
        change pullback.fst U.hom (𝟙 X) ≫ U.hom = pullback.snd U.hom (𝟙 X)
        exact (pullback.condition (f := U.hom) (g := 𝟙 X)).trans (Category.comp_id _)))
    (by
      intro U V a
      apply MorphismProperty.Over.Hom.ext
      exact (proetaleBaseChangeProjection (𝟙 X)).naturality a)

def proetaleAbPushforwardIdIso (X : Scheme.{u}) :
    (proetaleBaseChange (𝟙 X)).sheafPushforwardContinuous Ab.{u+1}
      (ProEt.topology X) (ProEt.topology X) ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (proetaleBaseChangeIdIso X) Ab.{u+1} (ProEt.topology X)

def proetaleAbInverseImageIdIso (X : Scheme.{u}) :
    proetaleAbInverseImage (𝟙 X) ≅ 𝟭 _ :=
  Adjunction.leftAdjointUniq
    ((proetaleAbInverseImageAdjunction (𝟙 X)).ofNatIsoRight (proetaleAbPushforwardIdIso X))
    Adjunction.id

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

def proetaleAbPushforwardCompIso :
    (proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X) ⋙
      (proetaleBaseChange g).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Z) (ProEt.topology Y) ≅
    (proetaleBaseChange (f ≫ g)).sheafPushforwardContinuous Ab.{u+1}
      (ProEt.topology Z) (ProEt.topology X) :=
  Functor.sheafPushforwardContinuousComp' (proetaleBaseChangeCompIso f g).symm Ab.{u+1}
    (ProEt.topology Z) (ProEt.topology Y) (ProEt.topology X)

def proetaleAbInverseImageCompIso :
    proetaleAbInverseImage g ⋙ proetaleAbInverseImage f ≅ proetaleAbInverseImage (f ≫ g) :=
  Adjunction.leftAdjointUniq
    (((proetaleAbInverseImageAdjunction g).comp (proetaleAbInverseImageAdjunction f)).ofNatIsoRight
      (proetaleAbPushforwardCompIso f g))
    (proetaleAbInverseImageAdjunction (f ≫ g))

end Ladic
