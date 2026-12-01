/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterLocal

/-! Multiplication of equivariant covering functions gives a section of
the product character sheaf. The fixed-section lift uses the equalizer,
rather than a numerical line model. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type w} [Group G] [Finite G]
  {K : Type v} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (χ ψ : G →* Kˣ) (V : X.ProEt)

theorem largeCharacterSection_mul_invariant
    (s : (characterSheaf a χ).val.obj (op V))
    (t : (characterSheaf a ψ).val.obj (op V)) (g : G) :
    ((characterCoveringAction a (χ * ψ) g).hom.val.app (op V))
      (characterSection a χ V s * characterSection a ψ V t) =
        characterSection a χ V s * characterSection a ψ V t := by
  apply ContinuousMap.ext
  intro x
  change ((χ g : K) * (ψ g : K)) *
      (characterSection a χ V s ((prod.map (a g).inv (𝟙 V)).left x) *
        characterSection a ψ V t ((prod.map (a g).inv (𝟙 V)).left x)) =
      characterSection a χ V s x * characterSection a ψ V t x
  rw [mul_mul_mul_comm, characterSection_equivariance, characterSection_equivariance]

def largeCharacterSectionProduct
    (s : (characterSheaf a χ).val.obj (op V))
    (t : (characterSheaf a ψ).val.obj (op V)) :
    (characterSheaf a (χ * ψ)).val.obj (op V) :=
  Classical.choose (invariantSection_existsUnique
    (characterCoveringAction a (χ * ψ)) (op V)
    (characterSection a χ V s * characterSection a ψ V t)
    (largeCharacterSection_mul_invariant a χ ψ V s t))

theorem largeCharacterSectionProduct_section
    (s : (characterSheaf a χ).val.obj (op V))
    (t : (characterSheaf a ψ).val.obj (op V)) :
    characterSection a (χ * ψ) V (largeCharacterSectionProduct a χ ψ V s t) =
      characterSection a χ V s * characterSection a ψ V t :=
  (Classical.choose_spec (invariantSection_existsUnique
    (characterCoveringAction a (χ * ψ)) (op V)
    (characterSection a χ V s * characterSection a ψ V t)
    (largeCharacterSection_mul_invariant a χ ψ V s t))).1

theorem largeCharacterSection_injective : Function.Injective (characterSection a χ V) := by
  haveI : Mono (characterSheafι a χ) :=
    ⟨fun _ _ h => invariantSheaf_hom_ext (characterCoveringAction a χ) h⟩
  exact (ModuleCat.mono_iff_injective
    ((SheafOfModules.evaluation (coefficientRing X K) (op V)).map
      (characterSheafι a χ))).mp inferInstance

theorem largeCharacterSectionProduct_add_left
    (s s' : (characterSheaf a χ).val.obj (op V))
    (t : (characterSheaf a ψ).val.obj (op V)) :
    largeCharacterSectionProduct a χ ψ V (s + s') t =
      largeCharacterSectionProduct a χ ψ V s t + largeCharacterSectionProduct a χ ψ V s' t := by
  apply largeCharacterSection_injective a (χ * ψ) V
  change (characterSheafι a (χ * ψ)).val.app (op V) _ =
    (characterSheafι a (χ * ψ)).val.app (op V) (_ + _)
  rw [map_add]
  change characterSection a (χ * ψ) V _ =
    characterSection a (χ * ψ) V _ + characterSection a (χ * ψ) V _
  rw [largeCharacterSectionProduct_section, largeCharacterSectionProduct_section,
    largeCharacterSectionProduct_section]
  have hsum : characterSection a χ V (s + s') =
      characterSection a χ V s + characterSection a χ V s' :=
    ((characterSheafι a χ).val.app (op V)).hom.map_add s s'
  rw [hsum, add_mul]

theorem largeCharacterSectionProduct_add_right
    (s : (characterSheaf a χ).val.obj (op V))
    (t t' : (characterSheaf a ψ).val.obj (op V)) :
    largeCharacterSectionProduct a χ ψ V s (t + t') =
      largeCharacterSectionProduct a χ ψ V s t + largeCharacterSectionProduct a χ ψ V s t' := by
  apply largeCharacterSection_injective a (χ * ψ) V
  change (characterSheafι a (χ * ψ)).val.app (op V) _ =
    (characterSheafι a (χ * ψ)).val.app (op V) (_ + _)
  rw [map_add]
  change characterSection a (χ * ψ) V _ =
    characterSection a (χ * ψ) V _ + characterSection a (χ * ψ) V _
  rw [largeCharacterSectionProduct_section, largeCharacterSectionProduct_section,
    largeCharacterSectionProduct_section]
  have hsum : characterSection a ψ V (t + t') =
      characterSection a ψ V t + characterSection a ψ V t' :=
    ((characterSheafι a ψ).val.app (op V)).hom.map_add t t'
  rw [hsum, mul_add]

end Ladic
