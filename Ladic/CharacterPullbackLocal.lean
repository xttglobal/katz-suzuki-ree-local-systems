/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterBaseChange
public import Ladic.CharacterLocal
public import Ladic.ProetaleSlicePullback
public import Ladic.SliceRestrictionDirectImage

@[expose] public section
universe u
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Geometric pullback carries the evaluation graph to the original graph. -/
@[reassoc]
theorem baseChangeProductProjection_graph {U V : Y.ProEt} (g : V ⟶ U) :
    (prod.lift ((proetaleBaseChange f).map g) (𝟙 _)).left ≫
      baseChangeProductProjection f U V =
    (proetaleBaseChangeProjection f).app V ≫ (prod.lift g (𝟙 V)).left := by
  let F := proetaleBaseChange f
  have h : prod.lift (F.map g) (𝟙 _) ≫ inv (prodComparison F U V) =
      F.map (prod.lift g (𝟙 V)) := by
    apply (cancel_mono (prodComparison F U V)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply prod.hom_ext
    · simp [← F.map_comp]
    · simp [← F.map_comp]
  have hl := congrArg (fun k => k.left) h
  change (prod.lift (F.map g) (𝟙 _)).left ≫ (inv (prodComparison F U V)).left =
    (F.map (prod.lift g (𝟙 V))).left at hl
  dsimp [baseChangeProductProjection]
  rw [← Category.assoc, hl]
  exact (proetaleBaseChangeProjection f).naturality (prod.lift g (𝟙 V))

variable {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {G : Type*} [Group G] [Finite G] {U : Y.ProEt}
  (a : G →* Aut U) (χ : G →* Kˣ)

/-- The induced map of character sections is the geometric pullback of functions. -/
theorem characterBaseChangeUnit_section (V : Y.ProEt)
    (s : (characterSheaf a χ).val.obj (Opposite.op V)) :
    characterSection ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ
      ((proetaleBaseChange f).obj V) ((characterBaseChangeUnit f a χ).val.app (Opposite.op V) s) =
    (characterSection a χ V s).comp (baseChangeProductProjection f U V).base.hom := by
  exact congrArg (fun k => k.val.app (Opposite.op V) s) (characterBaseChangeUnit_ι f a χ)

/-- Evaluation of the pulled-back character section commutes with geometric projection. -/
theorem characterBaseChangeUnit_evaluation (W : Over U)
    (s : (characterSheaf a χ).val.obj (Opposite.op W.left)) :
    (show C(((proetaleBaseChange f).obj W.left).left, K) from
      (characterEvaluation ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ).val.app
        (Opposite.op ((Over.post (proetaleBaseChange f)).obj W))
        ((characterBaseChangeUnit f a χ).val.app (Opposite.op W.left) s)) =
    (show C(W.left.left, K) from (characterEvaluation a χ).val.app (Opposite.op W) s).comp
      ((proetaleBaseChangeProjection f).app W.left).base.hom := by
  rw [characterEvaluation_apply, characterEvaluation_apply]
  change (characterSection ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ
    ((proetaleBaseChange f).obj W.left)
    ((characterBaseChangeUnit f a χ).val.app (Opposite.op W.left) s)).comp
      (prod.lift ((proetaleBaseChange f).map W.hom) (𝟙 _)).left.base.hom = _
  rw [characterBaseChangeUnit_section]
  apply ContinuousMap.ext
  intro x
  exact congrArg (characterSection a χ W.left s)
    (congrArg (fun k => k x) (baseChangeProductProjection_graph f W.hom))

/-- On the torsor slice, the character comparison is the coefficient-line map. -/
theorem characterBaseChangeUnit_local :
    (characterBaseChangeUnit f a χ).over U ≫
      (pushforwardRestrictionIso (coefficientBaseChange f K) U).hom.app
        (characterSheaf ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ) ≫
      (SheafOfModules.pushforward (coefficientOver (coefficientBaseChange f K) U)).map
        (characterEvaluation ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ) =
    characterEvaluation a χ ≫ SheafOfModules.unitToPushforwardObjUnit
      (coefficientOver (coefficientBaseChange f K) U) := by
  ext W s
  exact characterBaseChangeUnit_evaluation f a χ W.unop s

/-- The local coefficient-line equation persists through the coefficient-universe lift. -/
theorem characterBaseChangeUnit_lift_local
    [IsIso (proetaleDeckMap a)]
    [IsIso (proetaleDeckMap ((Functor.mapAut U (proetaleBaseChange f)).comp a))] :
    ((coefficientModuleLiftFunctor Y K).map (characterBaseChangeUnit f a χ) ≫
      (coefficientLiftPushforwardIso K f _).hom).over U ≫
      (pushforwardRestrictionIso (coefficientBaseChange f (ULift.{u + 1} K)) U).hom.app
        (liftCoefficientModule (characterSheaf ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ)) ≫
      (SheafOfModules.pushforward
        (coefficientOver (coefficientBaseChange f (ULift.{u + 1} K)) U)).map
        (liftCoefficientModuleLocalLineIso _ _
          (characterTrivialization ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ)).hom =
    (liftCoefficientModuleLocalLineIso _ _ (characterTrivialization a χ)).hom ≫
      SheafOfModules.unitToPushforwardObjUnit
        (coefficientOver (coefficientBaseChange f (ULift.{u + 1} K)) U) := by
  ext W s
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  exact congrArg (fun t : C(((proetaleBaseChange f).obj W.unop.left).left, K) => t x)
    (characterBaseChangeUnit_evaluation f a χ W.unop s.down)
end Ladic
