/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterSectionProductEvaluation
public import Ladic.CoefficientLiftLocal

/-! Compatibility of the product with the lifted character frames,
retaining the continuous coefficient ring. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type u} [Group G] [Finite G]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) [IsIso (proetaleDeckMap a)] (χ ψ : G →* Kˣ)

theorem characterSectionProduct_liftedEvaluation (W : (Over U)ᵒᵖ)
    (s : ((liftCoefficientModule (characterSheaf a χ)).over U).val.obj W)
    (t : ((liftCoefficientModule (characterSheaf a ψ)).over U).val.obj W) :
    (show C(W.unop.left.left, ULift.{u+1} K) from
      (liftCoefficientModuleLocalLineIso (characterSheaf a (χ * ψ)) U
        (characterTrivialization a (χ * ψ))).hom.val.app W
          (ULift.up (characterSectionProduct a χ ψ W.unop.left s.down t.down))) =
      (show C(W.unop.left.left, ULift.{u+1} K) from
        (liftCoefficientModuleLocalLineIso (characterSheaf a χ) U
          (characterTrivialization a χ)).hom.val.app W s) *
      (show C(W.unop.left.left, ULift.{u+1} K) from
        (liftCoefficientModuleLocalLineIso (characterSheaf a ψ) U
          (characterTrivialization a ψ)).hom.val.app W t) := by
  change continuousCoefficientLiftEquiv.symm
      ((characterEvaluation a (χ * ψ)).val.app W
        (characterSectionProduct a χ ψ W.unop.left s.down t.down)) =
    continuousCoefficientLiftEquiv.symm ((characterEvaluation a χ).val.app W s.down) *
      continuousCoefficientLiftEquiv.symm ((characterEvaluation a ψ).val.app W t.down)
  exact (congrArg
    (continuousCoefficientLiftEquiv (T := W.unop.left.left) (K := K)).symm
    (characterSectionProduct_evaluation a χ ψ W s.down t.down)).trans
      (continuousCoefficientLiftEquiv.symm.map_mul _ _)

end Ladic
