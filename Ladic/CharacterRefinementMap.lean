/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterFunctoriality

/-! An equivariant map of finite torsors induces a map of their
associated character sheaves, including change of the deck group. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U V : X.ProEt} {G H : Type u}
  [Group G] [Group H] [Finite G] [Finite H]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (b : H →* Aut V) (φ : G →* H) (χ : H →* Kˣ)
  (f : U ⟶ V) (hf : ∀ g, (a g).inv ≫ f = f ≫ (b (φ g)).inv)

def characterRefinementMap :
    characterSheaf b χ ⟶ characterSheaf a (χ.comp φ) :=
  invariantSheafLift (characterCoveringAction a (χ.comp φ))
    (characterSheafι b χ ≫ coveringPullback (coefficientRing X K) U f) (fun g => by
      have hn := characterCoveringAction_naturality a (b.comp φ) (χ.comp φ) f hf g
      change (characterCoveringAction b χ (φ g)).hom ≫
          coveringPullback (coefficientRing X K) U f =
        coveringPullback (coefficientRing X K) U f ≫
          (characterCoveringAction a (χ.comp φ) g).hom at hn
      calc
        _ = characterSheafι b χ ≫
            (coveringPullback (coefficientRing X K) U f ≫
              (characterCoveringAction a (χ.comp φ) g).hom) := Category.assoc _ _ _
        _ = characterSheafι b χ ≫
            ((characterCoveringAction b χ (φ g)).hom ≫
              coveringPullback (coefficientRing X K) U f) :=
          congrArg (fun k => characterSheafι b χ ≫ k) hn.symm
        _ = (characterSheafι b χ ≫ (characterCoveringAction b χ (φ g)).hom) ≫
            coveringPullback (coefficientRing X K) U f := (Category.assoc _ _ _).symm
        _ = _ := congrArg (fun k => k ≫ coveringPullback (coefficientRing X K) U f)
          (invariantSheafι_fixed (characterCoveringAction b χ) (φ g)))

theorem characterRefinementMap_ι :
    characterRefinementMap a b φ χ f hf ≫ characterSheafι a (χ.comp φ) =
      characterSheafι b χ ≫ coveringPullback (coefficientRing X K) U f :=
  invariantSheafLift_ι _ _ _

end Ladic
