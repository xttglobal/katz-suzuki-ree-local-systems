/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachEtaleTensor

/-! Huber, *A generalization of formal schemes and rigid analytic
varieties*, Corollary 3.4(i), Proposition 3.7 and Lemma 3.9(i):
strict affinoid fiber products and joint lifting of points. The two
elementary base-change statements concern ordinary finite étale maps
and rational localizations. Stability of arbitrary standard étale
composites follows here by pasting pushout squares. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Katz.Affinoid Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
variable {L : Type} [Field L] {v : Valuation L NNReal}

/-- Algebra and valuations in the completed tensor product, before
introducing étaleness or any site. The test target for its universal
property can be any complete Tate pair. -/
structure StrictFiberProduct {A B C : TatePair.{0}} (u : L →+* A.ring)
    (a : A ⟶ B) (b : A ⟶ C) (v : Valuation L NNReal) where
  pair : TatePair.{0}
  left : B ⟶ pair
  right : C ⟶ pair
  strict : Strict v pair (right.map.comp (b.map.comp u))
  pushout : IsPushout a b left right
  points : ∀ (x : B.points) (y : C.points), TatePair.Hom.points a x = TatePair.Hom.points b y →
    ∃ z : pair.points, TatePair.Hom.points left z = x ∧ TatePair.Hom.points right z = y

/-- Background on strict affinoid algebras. -/
structure HuberStrictAffinoids (v : Valuation L NNReal) : Prop where
  rationalStrict : ∀ {A B : TatePair.{0}} (u : L →+* A.ring) (a : A ⟶ B),
    Strict v A u → TatePair.RationalMap a → Strict v B (a.map.comp u)
  finiteStrict : ∀ {A B : TatePair.{0}} (u : L →+* A.ring) (a : A ⟶ B),
    Strict v A u → TatePair.FiniteEtaleMap a → Strict v B (a.map.comp u)
  tensor : ∀ {A B C : TatePair.{0}} (u : L →+* A.ring) (a : A ⟶ B) (b : A ⟶ C),
    Strict v A u → Strict v B (a.map.comp u) → Strict v C (b.map.comp u) →
    Nonempty (StrictFiberProduct u a b v)
  rationalBaseChange : ∀ {A B C Q : TatePair.{0}} (u : L →+* A.ring) (a : A ⟶ B) (b : A ⟶ C) (l : B ⟶ Q) (r : C ⟶ Q),
    Strict v A u → Strict v C (b.map.comp u) → IsPushout a b l r → TatePair.RationalMap a → TatePair.RationalMap r
  finiteBaseChange : ∀ {A B C Q : TatePair.{0}} (u : L →+* A.ring) (a : A ⟶ B) (b : A ⟶ C) (l : B ⟶ Q) (r : C ⟶ Q),
    Strict v A u → Strict v C (b.map.comp u) → IsPushout a b l r → TatePair.FiniteEtaleMap a → TatePair.FiniteEtaleMap r

variable (H : HuberStrictAffinoids v)

private def StrictPreserving (v : Valuation L NNReal) {A B : TatePair.{0}} (a : A ⟶ B) :=
  ∀ (u : L →+* A.ring), Strict v A u → Strict v B (a.map.comp u)

include H in
private theorem strictPreserving_of_standard {A B : TatePair.{0}} (a : A ⟶ B) (ha : TatePair.StandardMap a) :
    StrictPreserving v a := by
  induction ha with
  | id A => exact fun _ h => h
  | rational a h => exact fun u s => H.rationalStrict u a s h
  | finite a h => exact fun u s => H.finiteStrict u a s h
  | comp a b _ _ ih₁ ih₂ => exact fun u s => ih₂ _ (ih₁ u s)

include H in
theorem strictStandardStable_of_huber : StrictStandardStable v :=
  fun _ _ u a su ha => strictPreserving_of_standard H a ha u su

private def StandardAfterBaseChange (v : Valuation L NNReal) {A B : TatePair.{0}} (a : A ⟶ B) :=
  ∀ (u : L →+* A.ring), Strict v A u → ∀ {C Q : TatePair.{0}} (b : A ⟶ C) (l : B ⟶ Q) (r : C ⟶ Q),
    Strict v C (b.map.comp u) → IsPushout a b l r → TatePair.StandardMap r

include H in
private theorem standardAfterBaseChange {A B : TatePair.{0}} (a : A ⟶ B) (ha : TatePair.StandardMap a) :
    StandardAfterBaseChange v a := by
  induction ha with
  | id A =>
    intro u su C Q b l r sc po
    letI := po.isIso_inr_of_isIso
    exact .finite _ (TatePair.pairIso_finiteEtale (asIso r))
  | rational a h =>
    intro u su C Q b l r sc po
    exact .rational _ (H.rationalBaseChange u a b l r su sc po h)
  | finite a h =>
    intro u su C Q b l r sc po
    exact .finite _ (H.finiteBaseChange u a b l r su sc po h)
  | comp a b ha hb ih₁ ih₂ =>
    intro u su C Q g l r sc po
    have sb := strictPreserving_of_standard H a ha u su
    obtain ⟨t⟩ := H.tensor u a g su sb sc
    have fac : a ≫ (b ≫ l) = g ≫ r := (Category.assoc _ _ _).symm.trans po.w
    let m := t.pushout.desc (b ≫ l) r fac
    have lm : t.left ≫ m = b ≫ l := t.pushout.inl_desc _ _ _
    have rm : t.right ≫ m = r := t.pushout.inr_desc _ _ _
    have right : IsPushout b t.left l m := by
      apply IsPushout.of_left _ lm.symm t.pushout
      rwa [rm]
    have ground : t.left.map.comp (a.map.comp u) = t.right.map.comp (g.map.comp u) :=
      congrArg (fun h => (TatePair.Hom.map h).comp u) t.pushout.w
    rw [← rm]
    exact .comp _ _ (ih₁ u su g t.left t.right sc t.pushout)
      (ih₂ _ sb t.left l m (ground.symm ▸ t.strict) right)

def HuberStrictAffinoids.etaleGeometry : StrictEtaleGeometry v where
  stable := strictStandardStable_of_huber H
  fiberProduct u a b sa sb sc ha := by
    obtain ⟨t⟩ := H.tensor u a b sa sb sc
    exact ⟨⟨t.pair,t.left,t.right,t.pushout,
      fun hb => standardAfterBaseChange H b hb u sa a t.right t.left sb t.pushout.flip,
      fun h => standardAfterBaseChange H a h u sa b t.left t.right sc t.pushout,
      H.rationalBaseChange u a b t.left t.right sa sc t.pushout,
      H.finiteBaseChange u a b t.left t.right sa sc t.pushout,t.points⟩⟩

end Katz.AnalyticSite
