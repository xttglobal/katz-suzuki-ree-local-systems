/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselizationPresheafSections
public import Ladic.IndEtaleSpecBaseChange
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Sites.Pullback

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The explicit inverse-image construction: precompose by the
henselization right adjoint and then sheafify. -/
noncomputable def indEtaleHenselizationSheafPullback (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] :
    Sheaf (indEtaleAlgebraTopology R) (Type (u + 1)) ⥤
      Sheaf (indEtaleAlgebraTopology S) (Type (u + 1)) :=
  sheafToPresheaf (indEtaleAlgebraTopology R) (Type (u + 1)) ⋙
    (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (indEtaleHenselization R S).op.op ⋙
      presheafToSheaf (indEtaleAlgebraTopology S) (Type (u + 1))

/-- This construction is left adjoint to the algebra-site direct image. -/
noncomputable def indEtaleHenselizationSheafAdjunction (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] :
    indEtaleHenselizationSheafPullback R S ⊣
      (indEtaleBaseChangeFunctor R S).op.sheafPushforwardContinuous (Type (u + 1))
        (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S) :=
  (((indEtaleHenselizationAdjunction R S).op.op.whiskerLeft (Type (u + 1))).comp
    (sheafificationAdjunction (indEtaleAlgebraTopology S) (Type (u + 1)))).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf (indEtaleAlgebraTopology R) (Type (u + 1)))
      (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

instance indEtaleBaseChangeSheafPushforward_isRightAdjoint (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] :
    ((indEtaleBaseChangeFunctor R S).op.sheafPushforwardContinuous (Type (u + 1))
      (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S)).IsRightAdjoint :=
  (indEtaleHenselizationSheafAdjunction R S).isRightAdjoint

noncomputable def indEtaleHenselizationSheafPullbackIso (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] :
    indEtaleHenselizationSheafPullback R S ≅
      (indEtaleBaseChangeFunctor R S).op.sheafPullback (Type (u + 1))
        (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S) :=
  (indEtaleHenselizationSheafAdjunction R S).leftAdjointUniq
    ((indEtaleBaseChangeFunctor R S).op.sheafAdjunctionContinuous (Type (u + 1))
      (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S))

/-- The algebra-site inverse image is computed by sections on the
henselization when the target object splits weakly étale covers. -/
noncomputable def indEtalePullbackSplitSectionsEquiv (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (F : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (B : IndEtaleAlgebra S) (hB : HasSplitWeaklyEtaleCovers B.obj) :
    F.obj.obj (op ((indEtaleAlgebraSpec R).obj (.op ((indEtaleHenselization R S).obj B)))) ≃
      (((indEtaleBaseChangeFunctor R S).op.sheafPullback (Type (u + 1))
        (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S)).obj
          ((indEtaleAlgebraSheafEquiv R).inverse.obj F)).obj.obj (op (.op B)) := by
  let P := henselizationAffinePresheaf R S F
  let e := Equiv.ofBijective
    ((toSheafify (indEtaleAlgebraTopology S) P).app (op (.op B)))
    (henselizationAffinePresheaf_toSheafify_bijective R S F B hB)
  let i := ((sheafToPresheaf (indEtaleAlgebraTopology S) (Type (u + 1))).mapIso
    ((indEtaleHenselizationSheafPullbackIso R S).app
      ((indEtaleAlgebraSheafEquiv R).inverse.obj F))).app (op (.op B))
  exact e.trans (Equiv.ofBijective i.hom (ConcreteCategory.bijective_of_isIso i.hom))

end Ladic
