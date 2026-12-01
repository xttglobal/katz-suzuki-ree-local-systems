/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachSmallSlice
import GaussChartBanachCoverLift

/-! The strict small étale inclusion is cocontinuous once pulling back
a jointly surjective étale covering admits a jointly surjective covering
by standard affinoids. This hypothesis is stated on the big affinoid
basis, independently of the chosen chart. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {L : Type} [Field L] {v : Valuation L NNReal} {P : Scheme.{0}} {p : P ⟶ Spec (.of L)}

/-- Coverings by standard étale affinoids admit affinoid refinements
after arbitrary change of affinoid base. -/
def StrictEtaleCoverBaseChange (v : Valuation L NNReal) (p : P ⟶ Spec (.of L)) : Prop :=
  ∀ {X Y : (StrictTests v p)ᵒᵖ} (f : Y ⟶ X) (R : Presieve X), R ∈ strictPrecoverage v p X →
    ∃ (T : Presieve Y), T ∈ strictPrecoverage v p Y ∧ T.FactorsThruAlong R f

theorem smallOver_cocontinuous (U : (StrictTests v p)ᵒᵖ) (baseChange : StrictEtaleCoverBaseChange v p) :
    (standardTestsOver U).ι.IsCocontinuous (smallOverTopology U) ((strictTopology v p).over U) := by
  let F := (standardTestsOver U).ι ⋙ Over.forget U
  have hF : F.IsCocontinuous (smallOverTopology U) (strictTopology v p) := by
    apply cocontinuous_of_generating_refinements
    intro X R hR Y f
    obtain ⟨T,hT,refineCover⟩ := baseChange f R hR
    have le : Sieve.generate T ≤ (Sieve.generate R).pullback f := by
      rw [Sieve.generate_le_iff]
      intro V g hg
      obtain ⟨W,i,e,he,eq⟩ := refineCover hg
      exact ⟨W,i,e,he,eq⟩
    exact (smallOverTopology U).superset_covering (Sieve.functorPullback_monotone F Y le)
      (smallOver_generator_lifts Y T hT)
  constructor
  intro Y S hS
  have big := ((strictTopology v p).mem_over_iff S).mp hS
  have onSmall := hF.cover_lift big
  change (((Sieve.overEquiv Y.obj) S).functorPullback F) ∈ _ at onSmall
  rw [Sieve.functorPullback_comp] at onSmall
  change ((S.functorPushforward (Over.forget U)).functorPullback (Over.forget U)).functorPullback _ ∈ _ at onSmall
  rwa [Sieve.functorPullback_functorPushforward_overForget] at onSmall

def smallOverCoverage (U : (StrictTests v p)ᵒᵖ) (baseChange : StrictEtaleCoverBaseChange v p) :
    Coverage (SmallOver U) where
  toPrecoverage := smallOverPrecoverage U
  pullback := by
    intro X Y f R hR
    let F := (standardTestsOver U).ι ⋙ Over.forget U
    have hr : R.map F ∈ strictPrecoverage v p X.obj.left := smallOver_generator_maps X R hR
    obtain ⟨T,hT,refineCover⟩ := baseChange f.hom.left _ hr
    refine ⟨T.functorPullback F,?_,?_⟩
    · intro y
      obtain ⟨Z,g,gr,gs,gy⟩ := hT y
      let Q : SmallOver U := ⟨Over.mk (g ≫ Y.obj.hom),Katz.Affinoid.TatePair.StandardMap.comp _ _ Y.property gs⟩
      let h : Q ⟶ Y := ObjectProperty.homMk (Over.homMk g rfl)
      exact ⟨Q,h,gr,gs,gy⟩
    · intro Z g hg
      obtain ⟨W,i,e,he,comm⟩ := refineCover hg
      obtain ⟨W',ew,e',re',eqe⟩ := Presieve.map_iff.mp he
      subst W
      simp only [eqToHom_refl,Category.id_comp] at eqe
      subst e
      have wi : i ≫ W'.obj.hom = Z.obj.hom := by
        rw [← Over.w e'.hom,← Category.assoc]
        change i ≫ e'.hom.left = g.hom.left ≫ f.hom.left at comm
        rw [comm,Category.assoc,Over.w f.hom,Over.w g.hom]
      let h : Z ⟶ W' := ObjectProperty.homMk (Over.homMk i wi)
      exact ⟨W',h,e',re',ObjectProperty.hom_ext _ (Over.OverMorphism.ext comm)⟩

theorem smallOver_continuous (U : (StrictTests v p)ᵒᵖ) (baseChange : StrictEtaleCoverBaseChange v p)
    [HasPullbacks (SmallOver U)] [PreservesLimitsOfShape WalkingCospan (standardTestsOver U).ι] :
    (standardTestsOver U).ι.IsContinuous (smallOverTopology U) ((strictTopology v p).over U) where
  op_comp_isSheaf_of_types := by
    intro G
    let F := (standardTestsOver U).ι
    let J := smallOverCoverage U baseChange
    change Presieve.IsSheaf J.toPrecoverage.toGrothendieck (F.op ⋙ G.obj)
    rw [Coverage.toGrothendieck_toPrecoverage]
    apply (Presieve.isSheaf_coverage J _).mpr
    intro X R hr
    rw [Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks]
    apply ((isSheaf_iff_isSheaf_of_type _ _).mp G.property).isSheafFor
    rw [GrothendieckTopology.mem_over_iff]
    change (Sieve.generate (R.map F)).functorPushforward (Over.forget U) ∈ _
    rw [← Sieve.generate_map_eq_functorPushforward]
    apply Precoverage.generate_mem_toGrothendieck
    intro x
    obtain ⟨Y,g,gr,gs,gx⟩ := hr x
    exact ⟨Y.obj.left,g.hom.left,Presieve.map_map (Presieve.map_map gr),gs,gx⟩

end Katz.AnalyticSite
