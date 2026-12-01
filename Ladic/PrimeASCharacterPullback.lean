/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASCoverBaseChange
public import Ladic.PrimeASCharacterSheaf
public import Ladic.CharacterPullbackIso
public import Ladic.DeckMapTransport
public import Ladic.CharacterFunctoriality
public import Ladic.CharacterTorsorBaseChange

@[expose] public section

/-! # inverse image for the prime Artin–Schreier character sheaf
The equivariant base-change isomorphism of torsors identifies the character
sheaves. The canonical inverse-image comparison is then an isomorphism.
-/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [Nontrivial A] [CharP A p]
  [CommRing B] [Nontrivial B] [CharP B p] [Algebra A B]
  (ℓ : ℕ) [Fact ℓ.Prime] (f : A)

noncomputable def primeASLadicSheaf_baseChangedTorsorIso :
    torsorBaseChangedCharacterSheaf (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (primeASProetaleAction p f) (primeCoefficientCharacter p ℓ) ≅
      primeASLadicSheaf p ℓ (algebraMap A B f) :=
  characterSheafIso (primeASProetaleAction p (algebraMap A B f))
    (torsorBaseChangedDeckAction (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (primeASProetaleAction p f)) (primeCoefficientCharacter p ℓ)
    (primeASProetaleBaseChangeIso p f) (primeASProetaleBaseChangeIso_deck p f)

noncomputable def primeASLadicSheaf_pullbackComparison :
    pullbackLiftedCoefficientModule (primeCoefficientField p ℓ)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) (primeASLadicSheaf p ℓ f) ⟶
    liftCoefficientModule (primeASLadicSheaf p ℓ (algebraMap A B f)) :=
  characterPullbackComparison (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (primeASProetaleAction p f) (primeCoefficientCharacter p ℓ) ≫
  (coefficientModuleLiftFunctor (Spec (.of B)) (primeCoefficientField p ℓ)).map
    (primeASLadicSheaf_baseChangedTorsorIso p ℓ f).hom

instance primeASBaseChangedDeckMap_isIso :
    IsIso (proetaleDeckMap ((Functor.mapAut (primeASProetaleObject p f)
      (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A B))))).comp
        (primeASProetaleAction p f))) :=
  proetaleDeckMap_isIso_of_equivariant
    (primeASProetaleAction p (algebraMap A B f)) _
    (primeASProetaleBaseChangeIso p f) (primeASProetaleBaseChangeIso_deck p f)

instance primeASLadicSheaf_pullbackComparison_isIso :
    IsIso (primeASLadicSheaf_pullbackComparison p (B := B) ℓ f) := by
  haveI := characterPullbackComparison_isIso
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (primeASProetaleAction p f) (primeCoefficientCharacter p ℓ) (primeASProetaleObject_coversTop p f)
  change IsIso (characterPullbackComparison
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (primeASProetaleAction p f) (primeCoefficientCharacter p ℓ) ≫
    (coefficientModuleLiftFunctor (Spec (.of B)) (primeCoefficientField p ℓ)).map
      (primeASLadicSheaf_baseChangedTorsorIso p (B := B) ℓ f).hom)
  haveI : IsIso ((coefficientModuleLiftFunctor (Spec (.of B)) (primeCoefficientField p ℓ)).map
      (primeASLadicSheaf_baseChangedTorsorIso p (B := B) ℓ f).hom) :=
    (coefficientModuleLiftFunctor (Spec (.of B)) (primeCoefficientField p ℓ)).map_isIso _
  infer_instance

noncomputable def primeASLadicSheaf_pullbackIso :
    pullbackLiftedCoefficientModule (primeCoefficientField p ℓ)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) (primeASLadicSheaf p ℓ f) ≅
    liftCoefficientModule (primeASLadicSheaf p ℓ (algebraMap A B f)) :=
  asIso (primeASLadicSheaf_pullbackComparison p ℓ f)

end Ladic
