/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoveringFunctoriality
public import Ladic.InvariantFunctoriality
public import Ladic.CoefficientCharacter

@[expose] public section

/-! Character sheaves are invariant under equivariant isomorphisms of covering objects. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {X : Scheme.{u}} {K : Type v} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]
  {G : Type*} [Group G] [Finite G] {U V : X.ProEt}
  (a : G →* Aut U) (b : G →* Aut V) (χ : G →* Kˣ)

omit [Finite G] in
/-- Pullback of coefficient functions intertwines the character actions. -/
theorem characterCoveringAction_naturality (f : U ⟶ V)
    (hf : ∀ g, (a g).inv ≫ f = f ≫ (b g).inv) (g : G) :
    (characterCoveringAction b χ g).hom ≫ coveringPullback (coefficientRing X K) U f =
      coveringPullback (coefficientRing X K) U f ≫ (characterCoveringAction a χ g).hom := by
  change (coveringMap (coefficientRing X K) V (b g).inv ≫
      coefficientScalar (coveringModule (coefficientRing X K) V) (χ g : K)) ≫
      coveringPullback (coefficientRing X K) U f =
    coveringPullback (coefficientRing X K) U f ≫
      (coveringMap (coefficientRing X K) U (a g).inv ≫
        coefficientScalar (coveringModule (coefficientRing X K) U) (χ g : K))
  rw [Category.assoc, coefficientScalar_naturality, ← Category.assoc]
  have hmap : coveringMap (coefficientRing X K) V (b g).inv ≫
      coveringPullback (coefficientRing X K) U f =
      coveringPullback (coefficientRing X K) U f ≫ coveringMap (coefficientRing X K) U (a g).inv := by
    rw [← coveringPullback_end, ← coveringPullback_end, ← coveringPullback_comp,
      ← coveringPullback_comp, hf g]
  exact congrArg (fun k => k ≫ coefficientScalar _ (↑(χ g) : K)) hmap

/-- An equivariant covering isomorphism induces an isomorphism of the
associated character sheaves. The coefficient character is unchanged. -/
noncomputable def characterSheafIso (e : U ≅ V)
    (he : ∀ g, (a g).inv ≫ e.hom = e.hom ≫ (b g).inv) :
    characterSheaf b χ ≅ characterSheaf a χ :=
  invariantSheafIso (characterCoveringAction b χ) (characterCoveringAction a χ)
    (coveringPullbackIso (coefficientRing X K) U e)
    (characterCoveringAction_naturality a b χ e.hom he)

@[reassoc (attr := simp)]
theorem characterSheafIso_hom_ι (e : U ≅ V)
    (he : ∀ g, (a g).inv ≫ e.hom = e.hom ≫ (b g).inv) :
    (characterSheafIso a b χ e he).hom ≫ characterSheafι a χ =
      characterSheafι b χ ≫ coveringPullback (coefficientRing X K) U e.hom :=
  invariantSheafMap_ι (characterCoveringAction b χ) (characterCoveringAction a χ)
    (coveringPullbackIso (coefficientRing X K) U e).hom
    (characterCoveringAction_naturality a b χ e.hom he)
end Ladic
