/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.WittCoverBaseChange
import Ladic.WittCharacterSheaf
import Ladic.CharacterFunctoriality

/-! Character sheaves of the base-changed Witt torsor. This compares the
torsor constructions. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
open Suzuki
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  {G : Type*} [Group G] {U : Y.ProEt}

noncomputable def baseChangedDeckAction (a : G →* Aut U) :
    G →* Aut ((proetaleBaseChange f).obj U) :=
  (Functor.mapAut U (proetaleBaseChange f)).comp a

noncomputable def baseChangedCharacterSheaf
    {K : Type v} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [Finite G] (a : G →* Aut U) (χ : G →* Kˣ) :
    SheafOfModules.{max u v} (coefficientRing X K) :=
  characterSheaf (baseChangedDeckAction f a) χ

variable {A B : Type u} [CommRing A] [Nontrivial A] [CharP A 2]
  [CommRing B] [Nontrivial B] [CharP B 2] [Algebra A B]

/-- Base changing the torsor and retaining the character gives the
character sheaf of the scalar-extended phase. -/
noncomputable def wittCharacterSheaf_baseChangedTorsorIso
    {K : Type v} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    (F : W₂ A) (χ : Multiplicative (ZMod 4) →* Kˣ) :
    baseChangedCharacterSheaf (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (wittProetaleAction F) χ ≅
      characterSheaf (wittProetaleAction (W₂.map (algebraMap A B) F)) χ :=
  characterSheafIso (wittProetaleAction (W₂.map (algebraMap A B) F))
    (baseChangedDeckAction (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (wittProetaleAction F)) χ (wittProetaleBaseChangeIso F)
    (wittProetaleBaseChangeIso_deck F)

noncomputable def wittLadicSheaf_baseChangedTorsorIso
    {A B : Type} [CommRing A] [Nontrivial A] [CharP A 2]
    [CommRing B] [Nontrivial B] [CharP B 2] [Algebra A B]
    (ℓ : ℕ) [Fact ℓ.Prime] (F : W₂ A) :
    baseChangedCharacterSheaf (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (wittProetaleAction F) (fourthCoefficientCharacter ℓ) ≅
      wittLadicSheaf ℓ (W₂.map (algebraMap A B) F) :=
  wittCharacterSheaf_baseChangedTorsorIso F (fourthCoefficientCharacter ℓ)

theorem wittLadicSheaf_baseChangedTorsor_isLisse
    {A B : Type} [CommRing A] [Nontrivial A] [CharP A 2]
    [CommRing B] [Nontrivial B] [CharP B 2] [Algebra A B]
    (ℓ : ℕ) [Fact ℓ.Prime] (F : W₂ A) :
    IsLisseOfRank (baseChangedCharacterSheaf
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (wittProetaleAction F) (fourthCoefficientCharacter ℓ)) 1 :=
  isLisseOfRank_of_iso (wittLadicSheaf_baseChangedTorsorIso ℓ F).symm
    (wittLadicSheaf_isLisse ℓ _)
end Ladic
