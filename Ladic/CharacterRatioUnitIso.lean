/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterTensorInverseIso
public import Ladic.CoefficientTensorFunctor

/-! An isomorphism of two characters on the same torsor trivializes
their ratio. Fully faithful coefficient enlargement returns an
isomorphism of the original sheaves. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type u} [Group G] [Finite G]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) [IsIso (proetaleDeckMap a)] (χ ψ : G →* Kˣ)

def characterRatioUnitIso
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U))
    (e : characterSheaf a χ ≅ characterSheaf a ψ) :
    characterSheaf a (χ * ψ⁻¹) ≅ SheafOfModules.unit (coefficientRing X K) :=
  (coefficientModuleLiftFullyFaithful X K).preimageIso
    ((characterTensorProductIso a χ ψ⁻¹ hU).symm ≪≫
      (coefficientTensorRightFunctor (characterSheaf a ψ⁻¹)).mapIso e ≪≫
        characterTensorInverseIso a ψ hU)

end Ladic
