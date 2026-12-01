/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterSectionProductRestriction

/-! The character evaluation frame carries the section product to
multiplication in the coefficient ring on the torsor slice. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type u} [Group G] [Finite G]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (χ ψ : G →* Kˣ)

theorem characterSectionProduct_evaluation (W : (Over U)ᵒᵖ)
    (s : ((characterSheaf a χ).over U).val.obj W)
    (t : ((characterSheaf a ψ).over U).val.obj W) :
    (show C(W.unop.left.left, K) from
      (characterEvaluation a (χ * ψ)).val.app W
        (characterSectionProduct a χ ψ W.unop.left s t)) =
      (show C(W.unop.left.left, K) from (characterEvaluation a χ).val.app W s) *
        (show C(W.unop.left.left, K) from (characterEvaluation a ψ).val.app W t) := by
  rw [characterEvaluation_apply, characterEvaluation_apply, characterEvaluation_apply,
    characterSectionProduct_section]
  rfl

end Ladic
