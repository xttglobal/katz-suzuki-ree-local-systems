/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LargeCharacterSectionProductBilinear
public import Ladic.CharacterSectionProductBilinear

/-! The product of character sections respects the restriction maps of
the coefficient sheaves. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type w} [Group G] [Finite G]
  {K : Type v} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (χ ψ : G →* Kˣ)

theorem characterSection_restrict {V W : X.ProEt} (f : W ⟶ V)
    (s : (characterSheaf a χ).val.obj (op V)) :
    characterSection a χ W ((characterSheaf a χ).val.map f.op s) =
      (characterSection a χ V s).comp (prod.map (𝟙 U) f).left.base.hom :=
  PresheafOfModules.naturality_apply (characterSheafι a χ).val f.op s

theorem largeCharacterSectionProduct_restrict {V W : X.ProEt} (f : W ⟶ V)
    (s : (characterSheaf a χ).val.obj (op V))
    (t : (characterSheaf a ψ).val.obj (op V)) :
    (characterSheaf a (χ * ψ)).val.map f.op (largeCharacterSectionProduct a χ ψ V s t) =
      largeCharacterSectionProduct a χ ψ W
        ((characterSheaf a χ).val.map f.op s) ((characterSheaf a ψ).val.map f.op t) := by
  apply largeCharacterSection_injective a (χ * ψ) W
  rw [characterSection_restrict, largeCharacterSectionProduct_section,
    largeCharacterSectionProduct_section, characterSection_restrict, characterSection_restrict]
  rfl

variable {K₀ : Type u} [CommRing K₀] [TopologicalSpace K₀] [IsTopologicalRing K₀]
  {G₀ : Type u} [Group G₀] [Finite G₀] (a₀ : G₀ →* Aut U) (χ₀ ψ₀ : G₀ →* K₀ˣ)

theorem characterSectionProduct_restrict {V W : X.ProEt} (f : W ⟶ V)
    (s : (characterSheaf a₀ χ₀).val.obj (op V))
    (t : (characterSheaf a₀ ψ₀).val.obj (op V)) :
    (characterSheaf a₀ (χ₀ * ψ₀)).val.map f.op (characterSectionProduct a₀ χ₀ ψ₀ V s t) =
      characterSectionProduct a₀ χ₀ ψ₀ W
        ((characterSheaf a₀ χ₀).val.map f.op s) ((characterSheaf a₀ ψ₀).val.map f.op t) := by
  apply characterSection_injective a₀ (χ₀ * ψ₀) W
  rw [characterSection_restrict, characterSectionProduct_section,
    characterSectionProduct_section, characterSection_restrict, characterSection_restrict]
  rfl

end Ladic
