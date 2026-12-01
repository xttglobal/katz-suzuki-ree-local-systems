/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AnalyticCompactSupportMap
import GaussChartEtaleSpecializationSite
import CoverLiftingInverseImage
import Mathlib.AlgebraicGeometry.Sites.Pretopology

/-! The two maps of test spaces used for specialization and
analytification. To construct the associated geometric morphisms it
suffices to lift ordinary étale covering families at every valued point;
arbitrary covering sieves and all their refinements follow. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Katz.Affinoid
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000

variable {C : Type 1} [Category.{0} C] {T : Scheme.{0}} (F : C ⥤ Over T) (J : Precoverage C)
def AlgebraicCoverRefinement : Prop :=
  ∀ (X : C) (U : ((F).obj X).left.Cover.{0} Scheme.etalePrecoverage),
    ∃ R : Presieve X, R ∈ J X ∧ ∀ ⦃Y : C⦄ (g : Y ⟶ X), R g →
      ∃ (a : U.I₀) (f : ((F).obj Y).left ⟶ U.X a), f ≫ U.f a = (F.map g).left

theorem algebraicCover_cocontinuous (h : AlgebraicCoverRefinement F J) :
    (F).IsCocontinuous J.toGrothendieck (Scheme.etaleTopology.over T) := by
  let G := F ⋙ Over.forget T
  have big : G.IsCocontinuous J.toGrothendieck Scheme.etaleTopology := by
    constructor
    intro X S hS
    obtain ⟨U,hU⟩ := Scheme.mem_grothendieckTopology_iff.mp hS
    obtain ⟨R,hR,refineU⟩ := h X U
    apply J.toGrothendieck.superset_covering _ (Precoverage.generate_mem_toGrothendieck hR)
    apply Sieve.giGenerate.gc.le_iff_le.mpr
    intro Y g hg
    obtain ⟨a,f,eq⟩ := refineU g hg
    change S (F.map g).left
    rw [← eq]
    exact S.downward_closed (hU _ _ (Presieve.ofArrows.mk a)) f
  constructor
  intro X S hS
  have hbig := ((Scheme.etaleTopology).mem_over_iff S).mp hS
  have onC := big.cover_lift hbig
  change (((Sieve.overEquiv ((F).obj X)) S).functorPullback G) ∈ _ at onC
  rw [Sieve.functorPullback_comp] at onC
  change ((S.functorPushforward (Over.forget T)).functorPullback (Over.forget T)).functorPullback F ∈ _ at onC
  rwa [Sieve.functorPullback_functorPushforward_overForget] at onC

variable {B D : Type} [CommRing B] [CommRing D] (V : TatePair.{0}) (b : B →+* V.plus) (π : B) (s : D →+* B)
local notation "rF" => TatePair.formalReductionOnBasis V b π s
def ReductionEtaleCoverLifts : Prop :=
  ∀ (X : (TatePair.Neighborhood V)ᵒᵖ) (U : ((rF).obj X).left.Cover.{0} Scheme.etalePrecoverage)
      (z : X.unop.obj.right.points), ∃ (Y : (TatePair.Neighborhood V)ᵒᵖ) (g : Y ⟶ X),
    z ∈ Set.range (TatePair.Hom.points g.unop.hom.right) ∧
      ∃ (a : U.I₀) (f : ((rF).obj Y).left ⟶ U.X a), f ≫ U.f a = ((rF).map g).left

theorem reduction_cocontinuous (h : ReductionEtaleCoverLifts V b π s) :
    (rF).IsCocontinuous (TatePair.etaleTopology V) (Scheme.etaleTopology.over (Spec (.of D))) := by
  apply algebraicCover_cocontinuous
  intro X U
  let R : Presieve X := fun {Y} g => ∃ (a : U.I₀) (f : ((rF).obj Y).left ⟶ U.X a), f ≫ U.f a = ((rF).map g).left
  refine ⟨R,?_,fun {_} _ hg => hg⟩
  intro z
  obtain ⟨Y,g,hz,hg⟩ := h X U z
  exact ⟨Y,g,hg,hz⟩

variable {L : Type} [Field L] (v : Valuation L NNReal) {P : Scheme.{0}} (p : P ⟶ Spec (.of L))
local notation "aF" => testScheme v p
def AnalytificationEtaleCoverLifts : Prop :=
  ∀ (X : (StrictTests v p)ᵒᵖ) (U : ((aF).obj X).left.Cover.{0} Scheme.etalePrecoverage)
      (z : X.unop.obj.1.points), ∃ (Y : (StrictTests v p)ᵒᵖ) (g : Y ⟶ X),
    TatePair.StandardMap g.unop.hom.val ∧ z ∈ Set.range (TatePair.Hom.points g.unop.hom.val) ∧
      ∃ (a : U.I₀) (f : ((aF).obj Y).left ⟶ U.X a), f ≫ U.f a = ((aF).map g).left

theorem analytification_cocontinuous (h : AnalytificationEtaleCoverLifts v p) :
    (aF).IsCocontinuous (strictTopology v p) (Scheme.etaleTopology.over P) := by
  apply algebraicCover_cocontinuous
  intro X U
  let R : Presieve X := fun {Y} g => ∃ (a : U.I₀) (f : ((aF).obj Y).left ⟶ U.X a), f ≫ U.f a = ((aF).map g).left
  refine ⟨R,?_,fun {_} _ hg => hg⟩
  intro z
  obtain ⟨Y,g,std,hz,hg⟩ := h X U z
  exact ⟨Y,g,hg,std,hz⟩

end Katz.AnalyticSite
