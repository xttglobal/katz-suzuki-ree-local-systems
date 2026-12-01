/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterRefinementMap
public import Ladic.CharacterLocal
public import Ladic.LocalLineRefinement
public import Ladic.ModuleLocalIso

/-! Equivariant refinement identifies the original associated lines,
proved in the evaluation frames and descended from the torsor. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U V : X.ProEt} {G H : Type u}
  [Group G] [Group H] [Finite G] [Finite H]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (b : H →* Aut V) (φ : G →* H) (χ : H →* Kˣ)
  (f : U ⟶ V) (hf : ∀ g, (a g).inv ≫ f = f ≫ (b (φ g)).inv)

theorem characterRefinementMap_evaluation (W : (Over U)ᵒᵖ)
    (s : ((characterSheaf b χ).over U).val.obj W) :
    (show C(W.unop.left.left, K) from (characterEvaluation a (χ.comp φ)).val.app W
      ((characterRefinementMap a b φ χ f hf).val.app (op W.unop.left) s)) =
      (characterSection b χ W.unop.left s).comp
        (prod.lift (W.unop.hom ≫ f) (𝟙 W.unop.left)).left.base.hom := by
  have h := congrArg (fun k => k.val.app (op W.unop.left) s)
    (characterRefinementMap_ι a b φ χ f hf)
  change characterSection a (χ.comp φ) W.unop.left
      ((characterRefinementMap a b φ χ f hf).val.app (op W.unop.left) s) =
    (characterSection b χ W.unop.left s).comp
      (prod.map f (𝟙 W.unop.left)).left.base.hom at h
  rw [characterEvaluation_apply, h]
  have hp : prod.lift W.unop.hom (𝟙 W.unop.left) ≫
      prod.map f (𝟙 W.unop.left) = prod.lift (W.unop.hom ≫ f) (𝟙 W.unop.left) := by
    apply prod.hom_ext <;> simp
  ext x
  exact congrArg (fun q => characterSection b χ W.unop.left s (q.left x)) hp

variable [IsIso (proetaleDeckMap a)] [IsIso (proetaleDeckMap b)]

theorem characterRefinementMap_local_frame :
    (characterRefinementMap a b φ χ f hf).over U ≫
      (characterTrivialization a (χ.comp φ)).hom =
      (localLineRefinementIso (characterSheaf b χ) f (characterTrivialization b χ)).hom := by
  ext W s
  change (characterEvaluation a (χ.comp φ)).val.app W
      ((characterRefinementMap a b φ χ f hf).val.app (op W.unop.left) s) =
    (characterEvaluation b χ).val.app (op (Over.mk (W.unop.hom ≫ f))) s
  exact (characterRefinementMap_evaluation a b φ χ f hf W s).trans
    (characterEvaluation_apply b χ (op (Over.mk (W.unop.hom ≫ f))) s).symm

theorem characterRefinementMap_over_isIso :
    IsIso ((characterRefinementMap a b φ χ f hf).over U) := by
  let e := localLineRefinementIso (characterSheaf b χ) f (characterTrivialization b χ)
  let t := characterTrivialization a (χ.comp φ)
  have h : (characterRefinementMap a b φ χ f hf).over U = (e ≪≫ t.symm).hom := by
    apply (cancel_mono t.hom).mp
    exact (characterRefinementMap_local_frame a b φ χ f hf).trans (by simp [e, t])
  rw [h]
  infer_instance

def characterRefinementIso
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U)) :
    characterSheaf b χ ≅ characterSheaf a (χ.comp φ) := by
  letI := module_isIso_of_coversTop hU (characterRefinementMap a b φ χ f hf)
    (fun _ => characterRefinementMap_over_isIso a b φ χ f hf)
  exact asIso (characterRefinementMap a b φ χ f hf)

end Ladic
