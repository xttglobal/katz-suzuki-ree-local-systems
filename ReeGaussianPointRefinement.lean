/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianLocalEtaleCharts
import GaussChartBanachStrictFiberProducts

/-! Joint lifting of valuations on affinoid charts over a locally étale
affinoid. First shrink the common base at the common valuation, then
form two completed tensor products over the original base and a third
over the new standard neighborhood. The resulting test is standard
over the root chart, even when the common base is only locally étale. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite Katz.Affinoid TatePair
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {L : Type} [Field L] {v : Valuation L NNReal} (geo : StrictEtaleGeometry v)
variable {A U B C : TatePair.{0}} (u : L →+* A.ring) (sa : Strict v A u)
    (a : A ⟶ U) (saU : Strict v U (a.map.comp u)) (ha : LocallyStandard a)
    (b : U ⟶ B) (c : U ⟶ C) (hb : StandardMap (a ≫ b)) (hc : StandardMap (a ≫ c))

structure StandardPointRefinement (a : A ⟶ U) (b : U ⟶ B) (c : U ⟶ C) (x : B.points) (y : C.points) where
  T : TatePair.{0}
  left : B ⟶ T
  right : C ⟶ T
  square : b ≫ left = c ≫ right
  standard : StandardMap ((a ≫ b) ≫ left)
  point : T.points
  onLeft : Hom.points left point = x
  onRight : Hom.points right point = y

include geo sa saU ha hb hc in
theorem standardPointRefinement_exists (x : B.points) (y : C.points) (xy : Hom.points b x = Hom.points c y) :
    Nonempty (StandardPointRefinement a b c x y) := by
  obtain ⟨W,j,hj,⟨w,hw⟩,hW⟩ := ha (Hom.points b x)
  have sj : StandardMap j := by
    rcases hj with h | h
    · exact .finite _ (pairIso_finiteEtale (asIso j))
    · exact .rational _ h
  have sw := geo.stable _ _ _ _ saU sj
  have sb := geo.stable _ _ _ _ sa hb
  have sc := geo.stable _ _ _ _ sa hc
  obtain ⟨t⟩ := geo.fiberProduct (a.map.comp u) j b saU sw sb sj
  obtain ⟨s⟩ := geo.fiberProduct (a.map.comp u) j c saU sw sc sj
  obtain ⟨z,hz,hx⟩ := t.points w x hw
  obtain ⟨z',hz',hy⟩ := s.points w y (hw.trans xy)
  have hT : StandardMap ((a ≫ j) ≫ t.left) := by
    rw [Category.assoc,t.pushout.w,← Category.assoc]
    exact .comp _ _ hb (t.standardRight sj)
  have hS : StandardMap ((a ≫ j) ≫ s.left) := by
    rw [Category.assoc,s.pushout.w,← Category.assoc]
    exact .comp _ _ hc (s.standardRight sj)
  have ht := standardMap_between geo u sa (a ≫ j) _ t.left hW hT rfl
  have hs := standardMap_between geo u sa (a ≫ j) _ s.left hW hS rfl
  obtain ⟨q⟩ := geo.fiberProduct ((a ≫ j).map.comp u) t.left s.left
    (geo.stable _ _ _ _ sa hW) (geo.stable A _ u _ sa hT) (geo.stable A _ u _ sa hS) ht
  obtain ⟨zz,zl,zr⟩ := q.points z z' (hz.trans hz'.symm)
  refine ⟨⟨q.pair,t.right ≫ q.left,s.right ≫ q.right,?_,?_,zz,?_,?_⟩⟩
  · rw [← Category.assoc,← t.pushout.w,Category.assoc,q.pushout.w,← Category.assoc,s.pushout.w,Category.assoc]
  · rw [← Category.assoc]
    exact .comp _ _ (.comp _ _ hb (t.standardRight sj)) (q.standardLeft hs)
  · exact (congrArg (Hom.points t.right) zl).trans hx
  · exact (congrArg (Hom.points s.right) zr).trans hy

end Katz.AnalyticSite
