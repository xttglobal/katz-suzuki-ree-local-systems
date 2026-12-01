/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachNativeComparison
import GaussChartBanachOpenBaseChange
import GaussChartBanachAffinoidPullback

/-! A rational intersection in the functor of affinoid points represents
the inverse image of a chart on the small analytic étale site of every
strict test lying in its algebraic affine open. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Katz.Affinoid Ladic
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000
variable {L : Type} [Field L] {v : Valuation L NNReal} {P : Scheme.{0}} {p : P ⟶ Spec (.of L)}

def nativeTestProjection (X : (StrictTests v p)ᵒᵖ) (geo : StrictEtaleGeometry v) :
    (TatePair.Neighborhood X.unop.obj.1)ᵒᵖ ⥤ (StrictTests v p)ᵒᵖ :=
  pairBigInclusion X geo ⋙ Over.forget X

theorem nativeTest_continuous (X : (StrictTests v p)ᵒᵖ) (geo : StrictEtaleGeometry v) :
    (nativeTestProjection X geo).IsContinuous (TatePair.etaleTopology X.unop.obj.1) (strictTopology v p) := by
  letI := pairBig_continuous X geo
  exact Functor.isContinuous_comp _ _ _ ((strictTopology v p).over X) _

theorem nativeTest_cocontinuous (X : (StrictTests v p)ᵒᵖ) (geo : StrictEtaleGeometry v) :
    (nativeTestProjection X geo).IsCocontinuous (TatePair.etaleTopology X.unop.obj.1) (strictTopology v p) := by
  letI := pairBig_cocontinuous X geo
  exact isCocontinuous_comp _ _ _ ((strictTopology v p).over X)

def nativeTestRestriction (X : (StrictTests v p)ᵒᵖ) (geo : StrictEtaleGeometry v) :
    Sheaf (strictTopology v p) Ab.{1} ⥤ Sheaf (TatePair.etaleTopology X.unop.obj.1) Ab.{1} :=
  letI := nativeTest_continuous X geo
  (nativeTestProjection X geo).sheafPushforwardContinuous _ _ _

def rationalNeighborhood {M W : TatePair.{0}} (i : M ⟶ W) (hi : TatePair.RationalMap i) :
    (TatePair.Neighborhood M)ᵒᵖ := op ⟨Under.mk i,.rational _ hi⟩

theorem rationalNeighborhood_subterminal {M W : TatePair.{0}} (i : M ⟶ W) (hi : TatePair.RationalMap i) :
    IsSubterminal (rationalNeighborhood i hi) := by
  letI := TatePair.rationalMap_epi hi
  intro V g h
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply Under.UnderMorphism.ext
  exact (cancel_epi i).mp ((Under.w g.unop.hom).trans (Under.w h.unop.hom).symm)

section Affine
variable {A : Type} [CommRing A] (k : L →+* A) (j : Spec (.of A) ⟶ P) [IsOpenImmersion j]
  (square : j ≫ p = Spec.map (CommRingCat.ofHom k))
  {M N W : TatePair.{0}} (m : A →+* M.ring) (n : A →+* N.ring)
  (cm : Continuous (fun x : WithAbs (valuationRealAbsoluteValue v) => m (k x.ofAbs)))
  (gm : ∀ b : v.valuationSubring, m (k b.val) ∈ M.plus) (sm : Strict v M (m.comp k))
  (cn : Continuous (fun x : WithAbs (valuationRealAbsoluteValue v) => n (k x.ofAbs)))
  (gn : ∀ b : v.valuationSubring, n (k b.val) ∈ N.plus) (sn : Strict v N (n.comp k))
  (geo : StrictEtaleGeometry v)

def strictAffineTest (m : A →+* M.ring)
    (c : Continuous (fun x : WithAbs (valuationRealAbsoluteValue v) => m (k x.ofAbs)))
    (g : ∀ b : v.valuationSubring, m (k b.val) ∈ M.plus) (s : Strict v M (m.comp k)) :
    (StrictTests v p)ᵒᵖ := op ⟨affineTest v p k j square M m c g,s⟩

local notation "X" => strictAffineTest k j square m cm gm sm
local notation "O" => strictAffineTest k j square n cn gn sn
local notation "F" => nativeTestProjection X geo
variable (i : M ⟶ W) (hi : TatePair.RationalMap i) (q : N ⟶ W) (eq : q.map.comp n = i.map.comp m)
local notation "V" => rationalNeighborhood i hi

def affineIntersectionMap : (F).obj V ⟶ O := by
  refine Quiver.Hom.op (ObjectProperty.homMk (CategoryOfElements.homMk _ _ q ?_))
  apply Test.ext v p
  · exact congrArg (fun γ : A →+* W.ring => γ.comp k) eq
  · change Spec.map (CommRingCat.ofHom q.map) ≫ Spec.map (CommRingCat.ofHom n) ≫ j =
      Spec.map (CommRingCat.ofHom i.map) ≫ Spec.map (CommRingCat.ofHom m) ≫ j
    rw [← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp]
    exact congrArg (fun γ : A →+* W.ring => Spec.map (CommRingCat.ofHom γ) ≫ j) eq

local notation "a" => affineIntersectionMap (k := k) (j := j) (square := square) (m := m) (n := n) (cm := cm) (gm := gm) (sm := sm) (cn := cn) (gn := gn) (sn := sn) (geo := geo) (i := i) (hi := hi) (q := q) (eq := eq)
include eq in
theorem affineIntersection_represents
    (pullback : ∀ (Z : TatePair.{0}) (h : M ⟶ Z) (g : N ⟶ Z), g.map.comp n = h.map.comp m →
      ∃! b : W ⟶ Z, i ≫ b = h ∧ q ≫ b = g) :
    RepresentsOpenPreimage F a := by
  intro Z f
  let h := Z.unop.obj.hom
  let g := f.unop.hom.val
  have sq := congrArg Test.point f.unop.hom.property
  change Spec.map (CommRingCat.ofHom g.map) ≫ Spec.map (CommRingCat.ofHom n) ≫ j =
    Spec.map (CommRingCat.ofHom h.map) ≫ Spec.map (CommRingCat.ofHom m) ≫ j at sq
  rw [← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp] at sq
  have sq' : g.map.comp n = h.map.comp m := factorMap_unique j _ _ sq
  obtain ⟨b,⟨bi,bq⟩,uniq⟩ := pullback _ h g sq'
  let l : Z ⟶ V := (ObjectProperty.homMk (Under.homMk b bi)).op
  refine ⟨l,Quiver.Hom.unop_inj (strictHom_ext bq),?_⟩
  intro z hz
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply Under.UnderMorphism.ext
  exact uniq z.unop.hom.right ⟨Under.w z.unop.hom,congrArg (fun t => t.unop.hom.val) hz⟩

end Affine
end Katz.AnalyticSite
