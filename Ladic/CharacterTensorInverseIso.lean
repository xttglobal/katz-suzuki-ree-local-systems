/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterTensorProductIso
public import Ladic.DeckDescent
public import Ladic.ProetaleCover

/-! Deck descent identifies the trivial character with the coefficient
unit. The product isomorphism then identifies inverse characters as
inverse lines, with the coefficient enlargement. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type u} [Group G] [Finite G]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) [IsIso (proetaleDeckMap a)]

def characterTrivialUnitIso
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U)) :
    characterSheaf a (1 : G →* Kˣ) ≅ SheafOfModules.unit (coefficientRing X K) :=
  eqToIso (congrArg invariantSheaf (characterCoveringAction_trivial (K := K) a)) ≪≫
    (coefficientCoveringInvariantsIso (coefficientRing X K) a hU
      (proetale_deckGraphsCover_of_isIso a)).symm

def characterTensorInverseIso (χ : G →* Kˣ)
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U)) :
    coefficientTensor (characterSheaf a χ) (characterSheaf a χ⁻¹) ≅
      liftCoefficientModule (SheafOfModules.unit (coefficientRing X K)) :=
  characterTensorProductIso a χ χ⁻¹ hU ≪≫
    (coefficientModuleLiftFunctor X K).mapIso
      (eqToIso (congrArg (characterSheaf a) (mul_inv_cancel χ)) ≪≫
        characterTrivialUnitIso a hU)

end Ladic
