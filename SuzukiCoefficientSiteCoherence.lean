/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientOpenComposition
import Ladic.CoefficientPullbackIdentity
import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-! Coherence of coefficient direct image follows on sections from the
unique morphism of iterated pro-étale fiber products. -/
noncomputable section
namespace Suzuki.PointCoherence
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open CategoryTheory.Functor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 550000

variable {W X Y Z : Scheme.{0}}

abbrev siteObj {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.ProEt) :=
  (proetaleBaseChange f).obj U
abbrev first {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.ProEt) :
    (siteObj f U).left ⟶ U.left := pullback.fst U.hom f

def siteComp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) (U : Z.ProEt) :
    siteObj k U ⟶ siteObj f (siteObj g U) :=
  ((eqToIso (congrArg proetaleBaseChange h.symm)) ≪≫ proetaleBaseChangeCompIso f g).hom.app U

@[reassoc] theorem siteComp_first (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) (U : Z.ProEt) :
    (siteComp f g k h U).left ≫ first f (siteObj g U) ≫ first g U = first k U := by
  subst k
  simp only [siteComp, eqToIso_refl, Iso.refl_trans]
  exact proetaleBaseChangeCompIso_fst_fst f g U

@[reassoc] private theorem map_first (f : X ⟶ Y) {U V : Y.ProEt} (a : U ⟶ V) :
    ((proetaleBaseChange f).map a).left ≫ first f V = first f U ≫ a.left := by
  apply pullback.lift_fst

private theorem triple_ext (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) {A : W.ProEt} (U : Z.ProEt)
    (u v : A ⟶ siteObj f (siteObj g (siteObj h U)))
    (hf : u.left ≫ first f _ ≫ first g _ ≫ first h U =
      v.left ≫ first f _ ≫ first g _ ≫ first h U) : u = v := by
  let U₁ := siteObj h U
  let U₂ := siteObj g U₁
  have h₀ : u.left ≫ (siteObj f U₂).hom = v.left ≫ (siteObj f U₂).hom := u.w.trans v.w.symm
  have h₁ : (u.left ≫ first f U₂) ≫ U₂.hom = (v.left ≫ first f U₂) ≫ U₂.hom := by
    simp only [Category.assoc, first, pullback.condition]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₀).trans (Category.assoc _ _ _))
  have h₂ : ((u.left ≫ first f U₂) ≫ first g U₁) ≫ U₁.hom =
      ((v.left ≫ first f U₂) ≫ first g U₁) ≫ U₁.hom := by
    let L := u.left ≫ first f U₂
    let R := v.left ≫ first f U₂
    change (L ≫ first g U₁) ≫ U₁.hom = (R ≫ first g U₁) ≫ U₁.hom
    calc
      _ = (L ≫ U₂.hom) ≫ g := by
        exact (Category.assoc L _ _).trans ((congrArg (L ≫ ·)
          (show first g U₁ ≫ U₁.hom = U₂.hom ≫ g from pullback.condition)).trans
          (Category.assoc L _ _).symm)
      _ = (R ≫ U₂.hom) ≫ g := congrArg (· ≫ g) h₁
      _ = _ := by
        rw [Category.assoc R U₂.hom g, Category.assoc R (first g U₁) U₁.hom]
        exact congrArg (R ≫ ·) (pullback.condition (f := U₁.hom) (g := g)).symm
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext _ h₀
  apply pullback.hom_ext _ h₁
  apply pullback.hom_ext _ h₂
  simpa only [Category.assoc] using hf

theorem siteComp_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (fg : W ⟶ Y) (gh : X ⟶ Z) (fgh : W ⟶ Z)
    (a : f ≫ g = fg) (b : g ≫ h = gh) (c : f ≫ gh = fgh) (d : fg ≫ h = fgh) (U : Z.ProEt) :
    siteComp fg h fgh d U ≫ siteComp f g fg a (siteObj h U) =
      siteComp f gh fgh c U ≫ (proetaleBaseChange f).map (siteComp g h gh b U) := by
  apply triple_ext f g h
  change (_ ≫ _) ≫ _ ≫ _ ≫ _ = (_ ≫ _) ≫ _ ≫ _ ≫ _
  simp only [Category.assoc, siteComp_first_assoc, siteComp_first, map_first_assoc]

end Suzuki.PointCoherence
