/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CharacterBaseChange
import Ladic.WittCharacterBaseChange
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ladic
open Suzuki
variable {A B : Type} [CommRing A] [Nontrivial A] [CharP A 2]
  [CommRing B] [Nontrivial B] [CharP B 2] [Algebra A B]
  (ℓ : ℕ) [Fact ℓ.Prime] (F : W₂ A)

/-- The canonical inverse-image map for the AS-Witt character sheaf. Its
invertibility is proved in `Ladic.WittPullbackIso`. -/
noncomputable def wittLadicSheaf_pullbackComparison :
    pullbackLiftedCoefficientModule (fourthCoefficientField ℓ)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) (wittLadicSheaf ℓ F) ⟶
    liftCoefficientModule (wittLadicSheaf ℓ (W₂.map (algebraMap A B) F)) :=
  characterPullbackComparison (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (wittProetaleAction F) (fourthCoefficientCharacter ℓ) ≫
  (coefficientModuleLiftFunctor (Spec (.of B)) (fourthCoefficientField ℓ)).map
    (wittLadicSheaf_baseChangedTorsorIso ℓ F).hom
end Ladic
