/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachEtaleTensor

/-! The small strict-test site of an analytic affinoid agrees with the
small étale site formed directly from its underlying Huber pair. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Katz.Affinoid Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {L : Type} [Field L] {v : Valuation L NNReal} {P : Scheme.{0}} {p : P ⟶ Spec (.of L)}
variable (U : (StrictTests v p)ᵒᵖ) (geo : StrictEtaleGeometry v)

def smallTestOfPair : (TatePair.Neighborhood U.unop.obj.1)ᵒᵖ ⥤ SmallOver U where
  obj Y := asSmallTest U geo.stable Y.unop
  map f := (smallPairForgetFullyFaithful U).preimage f
  map_id X := (smallPairForgetFullyFaithful U).map_injective (by
    rw [Functor.FullyFaithful.map_preimage]
    exact ((smallPairForget U).map_id (asSmallTest U geo.stable X.unop)).symm)
  map_comp f g := (smallPairForgetFullyFaithful U).map_injective (by
    simp only [Functor.FullyFaithful.map_preimage,Functor.map_comp])

def smallPairSiteEquivalence : SmallOver U ≌ (TatePair.Neighborhood U.unop.obj.1)ᵒᵖ := by
  let F := smallPairForget U
  let FF := smallPairForgetFullyFaithful U
  let G := smallTestOfPair U geo
  refine CategoryTheory.Equivalence.mk F G (NatIso.ofComponents (fun X => FF.preimageIso (Iso.refl _)) ?_)
    (NatIso.ofComponents (fun _ => Iso.refl _) ?_)
  · intro X Y f
    apply FF.map_injective
    simp only [Functor.map_comp,Functor.comp_map,Functor.id_map,Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.map_preimage,Category.comp_id,Category.id_comp]
    exact (FF.map_preimage (F.map f)).symm
  · intro X Y f
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply Under.UnderMorphism.ext
    change 𝟙 _ ≫ f.unop.hom.right = f.unop.hom.right ≫ 𝟙 _
    simp

theorem smallSite_maps_generators {X : SmallOver U} (R : Presieve X) (hR : R ∈ smallOverPrecoverage U X) :
    R.map (smallPairForget U) ∈ TatePair.etalePrecoverage U.unop.obj.1 ((smallPairForget U).obj X) := by
  intro x
  obtain ⟨Y,g,hr,_,hy⟩ := hR x
  exact ⟨_,(smallPairForget U).map g,Presieve.map_map hr,hy⟩

theorem pairSite_maps_generators {X : (TatePair.Neighborhood U.unop.obj.1)ᵒᵖ} (R : Presieve X)
    (hR : R ∈ TatePair.etalePrecoverage U.unop.obj.1 X) :
    R.map (smallTestOfPair U geo) ∈ smallOverPrecoverage U ((smallTestOfPair U geo).obj X) := by
  intro x
  obtain ⟨Y,g,hr,hy⟩ := hR x
  let h := (smallTestOfPair U geo).map g
  exact ⟨_,h,Presieve.map_map hr,smallOver_map_standard geo h,hy⟩

theorem smallSite_continuous :
    (smallPairSiteEquivalence U geo).functor.IsContinuous (smallOverTopology U) (TatePair.etaleTopology U.unop.obj.1) := by
  rw [← Functor.le_inducedTopology_iff]
  apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
  intro X R hR
  rw [GrothendieckTopology.mem_toPrecoverage_iff,Functor.mem_inducedTopology_iff_of_isCoverDense,
    ← Sieve.generate_map_eq_functorPushforward]
  exact Precoverage.generate_mem_toGrothendieck (smallSite_maps_generators U R hR)

theorem pairSite_continuous :
    (smallPairSiteEquivalence U geo).inverse.IsContinuous (TatePair.etaleTopology U.unop.obj.1) (smallOverTopology U) := by
  rw [← Functor.le_inducedTopology_iff]
  apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
  intro X R hR
  rw [GrothendieckTopology.mem_toPrecoverage_iff,Functor.mem_inducedTopology_iff_of_isCoverDense,
    ← Sieve.generate_map_eq_functorPushforward]
  exact Precoverage.generate_mem_toGrothendieck (pairSite_maps_generators U geo R hR)

def smallPairSheafEquivalence (V : Type*) [Category* V] :
    Sheaf (smallOverTopology U) V ≌ Sheaf (TatePair.etaleTopology U.unop.obj.1) V := by
  let e := smallPairSiteEquivalence U geo
  letI : e.symm.functor.IsContinuous (TatePair.etaleTopology U.unop.obj.1) (smallOverTopology U) := pairSite_continuous U geo
  letI : e.symm.inverse.IsContinuous (smallOverTopology U) (TatePair.etaleTopology U.unop.obj.1) := smallSite_continuous U geo
  letI : e.inverse.IsDenseSubsite (TatePair.etaleTopology U.unop.obj.1) (smallOverTopology U) :=
    TatePair.siteEquivalence_dense e.symm (TatePair.etaleTopology U.unop.obj.1) (smallOverTopology U)
  exact e.sheafCongr (smallOverTopology U) (TatePair.etaleTopology U.unop.obj.1) V

end Katz.AnalyticSite
