/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachSmallPairs
import GaussChartBanachSmallCover
import GaussChartBanachEtaleSections
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The geometric facts used on the affinoid basis are expressed on
Huber pairs, independently of any analytification or chosen chart.
A strict affinoid fiber product is given by a completed tensor product.
Pulling back a rational localization or finite étale map preserves its
type, and a section of a separated étale morphism is open and closed.
The graph factorization then makes every map between standard étale
neighborhoods a standard map. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Ladic Katz.Affinoid
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
variable {L : Type} [Field L] {v : Valuation L NNReal}

/-- Affinoid form of Huber's fiber-product and étale base-change
theorems. Point lifting asks for a common extension of a pair of
valuations agreeing on the base. -/
structure StrictEtaleTensor {A B C : TatePair.{0}} (a : A ⟶ B) (b : A ⟶ C) where
  pair : TatePair.{0}
  left : B ⟶ pair
  right : C ⟶ pair
  pushout : IsPushout a b left right
  standardLeft : TatePair.StandardMap b → TatePair.StandardMap left
  standardRight : TatePair.StandardMap a → TatePair.StandardMap right
  rationalRight : TatePair.RationalMap a → TatePair.RationalMap right
  finiteRight : TatePair.FiniteEtaleMap a → TatePair.FiniteEtaleMap right
  points : ∀ (x : B.points) (y : C.points), TatePair.Hom.points a x = TatePair.Hom.points b y →
    ∃ z : pair.points, TatePair.Hom.points left z = x ∧ TatePair.Hom.points right z = y

/-- Standard background in strict affinoid geometry. All quantified
objects are complete Tate pairs. -/
structure StrictEtaleGeometry (v : Valuation L NNReal) : Prop where
  stable : StrictStandardStable v
  fiberProduct : ∀ {A B C : TatePair.{0}} (u : L →+* A.ring) (a : A ⟶ B) (b : A ⟶ C),
    Strict v A u → Strict v B (a.map.comp u) → Strict v C (b.map.comp u) →
    TatePair.StandardMap a → Nonempty (StrictEtaleTensor a b)

variable (geo : StrictEtaleGeometry v)

include geo in
private theorem standardMap_between_elementary {A B C : TatePair.{0}} (u : L →+* A.ring)
    (sa : Strict v A u) (a : A ⟶ B) (b : A ⟶ C) (g : B ⟶ C)
    (primitive : TatePair.RationalMap a ∨ TatePair.FiniteEtaleMap a) (hb : TatePair.StandardMap b) (w : a ≫ g = b) :
    TatePair.StandardMap g := by
  have ha : TatePair.StandardMap a := primitive.elim (.rational _) (.finite _)
  let sc := geo.stable _ _ _ _ sa hb
  obtain ⟨t⟩ := geo.fiberProduct u a b sa (geo.stable _ _ _ _ sa ha) sc ha
  have sq : a ≫ g = b ≫ 𝟙 C := by simpa using w
  let s := t.pushout.desc g (𝟙 C) sq
  have r : t.right ≫ s = 𝟙 C := t.pushout.inr_desc _ _ _
  have l : t.left ≫ s = g := t.pushout.inl_desc _ _ _
  rw [← l]
  apply TatePair.StandardMap.comp _ _ (t.standardLeft hb)
  exact .finite _ (primitive.elim (fun h => TatePair.rationalMap_section_finite (t.rationalRight h) s r)
    (fun h => TatePair.finiteEtaleMap_section (t.finiteRight h) s r))

private def StandardCancellation (v : Valuation L NNReal) {A B : TatePair.{0}} (a : A ⟶ B) : Prop :=
  ∀ (u : L →+* A.ring), Strict v A u → ∀ {C : TatePair.{0}} (b : A ⟶ C) (g : B ⟶ C),
    TatePair.StandardMap b → a ≫ g = b → TatePair.StandardMap g

include geo in
private theorem standardCancellation_of_standard {A B : TatePair.{0}} (a : A ⟶ B) (ha : TatePair.StandardMap a) :
    StandardCancellation v a := by
  induction ha with
  | id A =>
    intro u sa C b g hb w
    rw [Category.id_comp] at w
    exact w.symm ▸ hb
  | rational a h =>
    intro u sa C b g hb w
    exact standardMap_between_elementary geo u sa a b g (.inl h) hb w
  | finite a h =>
    intro u sa C b g hb w
    exact standardMap_between_elementary geo u sa a b g (.inr h) hb w
  | comp a b ha hb ih₁ ih₂ =>
    intro u sa D h g sh w
    have middle := ih₁ u sa h (b ≫ g) sh ((Category.assoc _ _ _).symm.trans w)
    exact ih₂ (a.map.comp u) (geo.stable _ _ _ _ sa ha) _ g middle rfl

include geo in
theorem standardMap_between {A B C : TatePair.{0}} (u : L →+* A.ring)
    (sa : Strict v A u) (a : A ⟶ B) (b : A ⟶ C) (g : B ⟶ C)
    (ha : TatePair.StandardMap a) (hb : TatePair.StandardMap b) (w : a ≫ g = b) :
    TatePair.StandardMap g :=
  standardCancellation_of_standard geo a ha u sa b g hb w

variable {P : Scheme.{0}} {p : P ⟶ Spec (.of L)}

theorem strict_ground {X Y : StrictTests v p} (f : X ⟶ Y) :
    f.hom.val.map.comp X.obj.2.ground = Y.obj.2.ground :=
  congrArg Test.ground f.hom.property

include geo in
theorem smallOver_map_standard {U : (StrictTests v p)ᵒᵖ} {X Y : SmallOver U} (f : X ⟶ Y) :
    TatePair.StandardMap f.hom.left.unop.hom.val :=
  standardMap_between geo _ U.unop.property _ _ _ Y.property X.property
    (congrArg (fun k : X.obj.left ⟶ U => k.unop.hom.val) (Over.w f.hom))

include geo in
theorem strictCoverBaseChange_of_geometry : StrictEtaleCoverBaseChange v p := by
  intro X Y f R hR
  let T : Presieve Y := fun {V} g => TatePair.StandardMap g.unop.hom.val ∧
    ∃ (W : (StrictTests v p)ᵒᵖ) (h : V ⟶ W) (i : W ⟶ X), R i ∧ h ≫ i = g ≫ f
  refine ⟨T,?_,fun Z g hg => hg.2⟩
  intro x
  obtain ⟨W,i,hi,si,y,hy⟩ := hR (TatePair.Hom.points f.unop.hom.val x)
  obtain ⟨t⟩ := geo.fiberProduct X.unop.obj.2.ground i.unop.hom.val f.unop.hom.val X.unop.property
    ((strict_ground i.unop) ▸ W.unop.property) ((strict_ground f.unop) ▸ Y.unop.property) si
  obtain ⟨z,_,hz⟩ := t.points y x hy
  let V : StrictTests v p := ⟨⟨t.pair,Test.restrict v p Y.unop.obj.2 t.right⟩,
    geo.stable _ _ _ _ Y.unop.property (t.standardRight si)⟩
  let g : Y.unop ⟶ V := ObjectProperty.homMk ⟨t.right,rfl⟩
  let h := strictHomOver i.unop (f.unop ≫ g) t.left t.pushout.w
  have w : h.op ≫ i = g.op ≫ f := by
    apply Quiver.Hom.unop_inj
    exact ObjectProperty.hom_ext _ (Subtype.ext t.pushout.w)
  exact ⟨op V,g.op,⟨t.standardRight si,W,h.op,i,hi,w⟩,t.standardRight si,z,hz⟩

end Katz.AnalyticSite
