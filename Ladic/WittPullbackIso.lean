/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CharacterPullbackIso
import Ladic.DeckMapTransport
import Ladic.WittPullbackComparison
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
open Suzuki
variable {A B : Type} [CommRing A] [Nontrivial A] [CharP A 2]
  [CommRing B] [Nontrivial B] [CharP B 2] [Algebra A B]
  (ℓ : ℕ) [Fact ℓ.Prime] (F : W₂ A)

/-- The base-changed Witt action satisfies the geometric torsor criterion. -/
instance wittBaseChangedDeckMap_isIso :
    IsIso (proetaleDeckMap ((Functor.mapAut (wittProetaleObject F)
      (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A B))))).comp
        (wittProetaleAction F))) :=
  proetaleDeckMap_isIso_of_equivariant
    (wittProetaleAction (W₂.map (algebraMap A B) F)) _
    (wittProetaleBaseChangeIso F) (wittProetaleBaseChangeIso_deck F)

/-- The canonical AS-Witt inverse-image comparison is an isomorphism. -/
instance wittLadicSheaf_pullbackComparison_isIso :
    IsIso (wittLadicSheaf_pullbackComparison (B := B) ℓ F) := by
  haveI := characterPullbackComparison_isIso
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (wittProetaleAction F) (fourthCoefficientCharacter ℓ) (wittProetaleObject_coversTop F)
  change IsIso (characterPullbackComparison
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (wittProetaleAction F) (fourthCoefficientCharacter ℓ) ≫
    (coefficientModuleLiftFunctor (Spec (.of B)) (fourthCoefficientField ℓ)).map
      (wittLadicSheaf_baseChangedTorsorIso (B := B) ℓ F).hom)
  haveI : IsIso ((coefficientModuleLiftFunctor (Spec (.of B)) (fourthCoefficientField ℓ)).map
      (wittLadicSheaf_baseChangedTorsorIso (B := B) ℓ F).hom) :=
    (coefficientModuleLiftFunctor (Spec (.of B)) (fourthCoefficientField ℓ)).map_isIso _
  infer_instance

/-- Inverse image identifies the AS-Witt character sheaf with the character sheaf
of the scalar-extended phase, in the lifted coefficient universe. -/
noncomputable def wittLadicSheaf_pullbackIso :
    pullbackLiftedCoefficientModule (fourthCoefficientField ℓ)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) (wittLadicSheaf ℓ F) ≅
    liftCoefficientModule (wittLadicSheaf ℓ (W₂.map (algebraMap A B) F)) :=
  asIso (wittLadicSheaf_pullbackComparison ℓ F)
end Ladic
