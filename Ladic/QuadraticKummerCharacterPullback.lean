/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerCoverBaseChange
public import Ladic.QuadraticKummerCharacter
public import Ladic.CharacterPullbackIso
public import Ladic.DeckMapTransport
public import Ladic.CharacterFunctoriality
public import Ladic.CharacterTorsorBaseChange

@[expose] public section

/-! # inverse image for the quadratic Kummer character sheaf
The equivariant base-change isomorphism of torsors identifies the character
sheaves. The canonical inverse-image comparison is then an isomorphism.
-/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {A B : Type} [CommRing A] [Nontrivial A] [CharP A 3]
  [CommRing B] [Nontrivial B] [CharP B 3] [Algebra A B]
  (ℓ : ℕ) [Fact ℓ.Prime] (f : Aˣ)

noncomputable def quadraticKummerLadicSheaf_baseChangedTorsorIso :
    torsorBaseChangedCharacterSheaf (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (quadraticKummerProetaleAction f) (quadraticSignCharacter (primeCoefficientField 3 ℓ)) ≅
      quadraticKummerLadicSheaf ℓ (Units.map (algebraMap A B).toMonoidHom f) :=
  characterSheafIso (quadraticKummerProetaleAction (Units.map (algebraMap A B).toMonoidHom f))
    (torsorBaseChangedDeckAction (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (quadraticKummerProetaleAction f)) (quadraticSignCharacter (primeCoefficientField 3 ℓ))
    (quadraticKummerProetaleBaseChangeIso f) (quadraticKummerProetaleBaseChangeIso_deck f)

noncomputable def quadraticKummerLadicSheaf_pullbackComparison :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) (quadraticKummerLadicSheaf ℓ f) ⟶
    liftCoefficientModule (quadraticKummerLadicSheaf ℓ (Units.map (algebraMap A B).toMonoidHom f)) :=
  characterPullbackComparison (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (quadraticKummerProetaleAction f) (quadraticSignCharacter (primeCoefficientField 3 ℓ)) ≫
  (coefficientModuleLiftFunctor (Spec (.of B)) (primeCoefficientField 3 ℓ)).map
    (quadraticKummerLadicSheaf_baseChangedTorsorIso ℓ f).hom

instance quadraticKummerBaseChangedDeckMap_isIso :
    IsIso (proetaleDeckMap ((Functor.mapAut (quadraticKummerProetaleObject f)
      (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A B))))).comp
        (quadraticKummerProetaleAction f))) :=
  proetaleDeckMap_isIso_of_equivariant
    (quadraticKummerProetaleAction (Units.map (algebraMap A B).toMonoidHom f)) _
    (quadraticKummerProetaleBaseChangeIso f) (quadraticKummerProetaleBaseChangeIso_deck f)

instance quadraticKummerLadicSheaf_pullbackComparison_isIso :
    IsIso (quadraticKummerLadicSheaf_pullbackComparison (B := B) ℓ f) := by
  haveI := characterPullbackComparison_isIso
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (quadraticKummerProetaleAction f) (quadraticSignCharacter (primeCoefficientField 3 ℓ)) (quadraticKummerProetaleObject_coversTop f)
  change IsIso (characterPullbackComparison
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (quadraticKummerProetaleAction f) (quadraticSignCharacter (primeCoefficientField 3 ℓ)) ≫
    (coefficientModuleLiftFunctor (Spec (.of B)) (primeCoefficientField 3 ℓ)).map
      (quadraticKummerLadicSheaf_baseChangedTorsorIso (B := B) ℓ f).hom)
  haveI : IsIso ((coefficientModuleLiftFunctor (Spec (.of B)) (primeCoefficientField 3 ℓ)).map
      (quadraticKummerLadicSheaf_baseChangedTorsorIso (B := B) ℓ f).hom) :=
    (coefficientModuleLiftFunctor (Spec (.of B)) (primeCoefficientField 3 ℓ)).map_isIso _
  infer_instance

noncomputable def quadraticKummerLadicSheaf_pullbackIso :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) (quadraticKummerLadicSheaf ℓ f) ≅
    liftCoefficientModule (quadraticKummerLadicSheaf ℓ (Units.map (algebraMap A B).toMonoidHom f)) :=
  asIso (quadraticKummerLadicSheaf_pullbackComparison ℓ f)

end Ladic
