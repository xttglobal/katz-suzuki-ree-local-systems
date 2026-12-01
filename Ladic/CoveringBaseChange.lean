/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChange
public import Ladic.CoefficientCharacter
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The product projection used to pull back covering coefficient functions. -/
noncomputable def baseChangeProductProjection (U V : Y.ProEt) :
    (((proetaleBaseChange f).obj U) ⨯ ((proetaleBaseChange f).obj V)).left ⟶ (U ⨯ V).left :=
  (inv (prodComparison (proetaleBaseChange f) U V)).left ≫
    (proetaleBaseChangeProjection f).app (U ⨯ V)

@[reassoc]
theorem baseChangeProductProjection_naturality {U V U' V' : Y.ProEt}
    (a : U ⟶ U') (b : V ⟶ V') :
    (prod.map ((proetaleBaseChange f).map a) ((proetaleBaseChange f).map b)).left ≫
      baseChangeProductProjection f U' V' =
    baseChangeProductProjection f U V ≫ (prod.map a b).left := by
  let F := proetaleBaseChange f
  have h : prod.map (F.map a) (F.map b) ≫ inv (prodComparison F U' V') =
      inv (prodComparison F U V) ≫ F.map (prod.map a b) := by
    apply (cancel_mono (prodComparison F U' V')).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [prodComparison_natural]
    simp
  have hl := congrArg (fun k => k.left) h
  change (prod.map (F.map a) (F.map b)).left ≫ (inv (prodComparison F U' V')).left =
    (inv (prodComparison F U V)).left ≫ (F.map (prod.map a b)).left at hl
  dsimp [baseChangeProductProjection]
  rw [← Category.assoc, hl, Category.assoc]
  have hn := (proetaleBaseChangeProjection f).naturality (prod.map a b)
  exact (congrArg (fun k => (inv (prodComparison F U V)).left ≫ k) hn).trans
    (Category.assoc _ _ _).symm

@[reassoc (attr := simp)]
theorem baseChangeProductProjection_snd (U V : Y.ProEt) :
    baseChangeProductProjection f U V ≫ (prod.snd : U ⨯ V ⟶ V).left =
      (prod.snd : (proetaleBaseChange f).obj U ⨯ (proetaleBaseChange f).obj V ⟶ _).left ≫
        (proetaleBaseChangeProjection f).app V := by
  dsimp [baseChangeProductProjection]
  have hn := (proetaleBaseChangeProjection f).naturality (prod.snd : U ⨯ V ⟶ V)
  change ((proetaleBaseChange f).map prod.snd).left ≫ _ =
    (proetaleBaseChangeProjection f).app (U ⨯ V) ≫ (prod.snd : U ⨯ V ⟶ V).left at hn
  rw [Category.assoc, ← hn, ← Category.assoc]
  exact congrArg (fun k => k.left ≫ (proetaleBaseChangeProjection f).app V)
    (inv_prodComparison_map_snd (proetaleBaseChange f) (A := U) (B := V))
end Ladic

namespace Ladic
universe v
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (K : Type v)
  [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] (U : Y.ProEt)

/-- Pull back covering coefficient functions along the base-change projection. -/
noncomputable def coveringBaseChangeMap :
    coveringModule (coefficientRing Y K) U ⟶
      (coefficientPushforward f K).obj
        (coveringModule (coefficientRing X K) ((proetaleBaseChange f).obj U)) where
  val.app V := ModuleCat.ofHom
    (X := (coveringModule (coefficientRing Y K) U).val.obj V)
    (Y := ((coefficientPushforward f K).obj
      (coveringModule (coefficientRing X K) ((proetaleBaseChange f).obj U))).val.obj V) {
    toFun := fun s => (show C((U ⨯ V.unop).left, K) from s).comp
      (baseChangeProductProjection f U V.unop).base.hom
    map_add' := by intro s t; rfl
    map_smul' := by
      intro r s
      change C(V.unop.left, K) at r
      change C((U ⨯ V.unop).left, K) at s
      apply ContinuousMap.ext
      intro x
      change r ((prod.snd : U ⨯ V.unop ⟶ _).left
          (baseChangeProductProjection f U V.unop x)) * s (baseChangeProductProjection f U V.unop x) =
        r ((proetaleBaseChangeProjection f).app V.unop
          ((prod.snd : (proetaleBaseChange f).obj U ⨯ (proetaleBaseChange f).obj V.unop ⟶ _).left x)) *
          s (baseChangeProductProjection f U V.unop x)
      exact congrArg (fun y => r y * s (baseChangeProductProjection f U V.unop x))
        (congrArg (fun g => g x) (baseChangeProductProjection_snd f U V.unop)) }
  val.naturality {V W} g := by
    ext s
    change C((U ⨯ V.unop).left, K) at s
    apply ContinuousMap.ext
    intro x
    change s ((prod.map (𝟙 U) g.unop).left (baseChangeProductProjection f U W.unop x)) =
      s (baseChangeProductProjection f U V.unop
        ((prod.map (𝟙 ((proetaleBaseChange f).obj U)) ((proetaleBaseChange f).map g.unop)).left x))
    have h := baseChangeProductProjection_naturality f (𝟙 U) g.unop
    rw [(proetaleBaseChange f).map_id] at h
    exact congrArg s (congrArg (fun k => k x) h).symm
end Ladic
