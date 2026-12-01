/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachRationalIso
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.Sites.Equivalence

/-! Isomorphisms of complete Tate pairs carry the affinoid basis of the
small étale site to itself. Underlying test pairs and their morphisms are
unchanged by composition on the base; therefore jointly surjective
coverings on Spa are preserved. -/
noncomputable section
namespace Katz.Affinoid.TatePair
open CategoryTheory ValuationSpectrum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u v w
variable {A B C : TatePair.{u}}

theorem pairIso_finiteEtale (e : A ≅ B) : FiniteEtaleMap e.hom := by
  letI α : Algebra A.ring B.ring := e.hom.map.toAlgebra
  letI β : Algebra A.plus B.ring := (e.hom.map.comp A.plus.subtype).toAlgebra
  let t : A.ring ≃ₐ[A.ring] B.ring := { pairIsoRingEquiv e with commutes' := fun _ => rfl }
  let ct : A.ring ≃L[A.ring] B.ring := ⟨t.toLinearEquiv,e.hom.cont,e.inv.cont⟩
  refine ⟨Module.Finite.of_surjective t.toLinearMap t.surjective,Algebra.Etale.of_equiv t,IsModuleTopology.iso ct,?_⟩
  apply le_antisymm
  · intro x hx
    let h : A.plus →+* B.plus := (e.hom.map.comp A.plus.subtype).codRestrict B.plus (fun b => e.hom.integral _ b.property)
    exact B.integralElements.isIntegrallyClosed x (IsIntegral.map_of_comp_eq h (RingHom.id B.ring) (RingHom.ext fun _ => rfl) hx)
  · intro x hx
    let b : A.plus := ⟨e.inv.map x,e.inv.integral x hx⟩
    have eq : algebraMap A.plus B.ring b = x := RingHom.congr_fun (congrArg Hom.map e.inv_hom_id) x
    rw [← eq]
    exact isIntegral_algebraMap

def neighborhoodChange {A B : TatePair.{u}} (f : A ⟶ B) (hf : StandardMap f) : Neighborhood B ⥤ Neighborhood A :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Under.map f) (fun X => StandardMap.comp f _ hf X.property)

def neighborhoodCongr (e : A ≅ B) : Neighborhood B ≌ Neighborhood A where
  functor := neighborhoodChange e.hom (.finite _ (pairIso_finiteEtale e))
  inverse := neighborhoodChange e.inv (.finite _ (pairIso_finiteEtale e.symm))
  unitIso := NatIso.ofComponents (fun X => ObjectProperty.isoMk _ ((Under.mapIso e).unitIso.app X.obj))
    (fun f => ObjectProperty.hom_ext _ ((Under.mapIso e).unitIso.hom.naturality f.hom))
  counitIso := NatIso.ofComponents (fun X => ObjectProperty.isoMk _ ((Under.mapIso e).counitIso.app X.obj))
    (fun f => ObjectProperty.hom_ext _ ((Under.mapIso e).counitIso.hom.naturality f.hom))
  functor_unitIso_comp X := ObjectProperty.hom_ext _ ((Under.mapIso e).functor_unit_comp X.obj)

theorem neighborhoodChange_maps_cover {f : A ⟶ B} (hf : StandardMap f) {X : (Neighborhood B)ᵒᵖ}
    (R : Presieve X) (cover : R ∈ etalePrecoverage B X) :
    R.map (neighborhoodChange f hf).op ∈ etalePrecoverage A ((neighborhoodChange f hf).op.obj X) := by
  intro x
  obtain ⟨Y,g,hr,hx⟩ := cover x
  exact ⟨_,(neighborhoodChange f hf).op.map g,⟨hr⟩,hx⟩

theorem neighborhoodCongr_continuous (e : A ≅ B) :
    (neighborhoodCongr e).op.functor.IsContinuous (etaleTopology B) (etaleTopology A) := by
  let F := (neighborhoodCongr e).op.functor
  change F.IsContinuous _ _
  rw [← Functor.le_inducedTopology_iff]
  apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
  intro X R hR
  rw [GrothendieckTopology.mem_toPrecoverage_iff,Functor.mem_inducedTopology_iff_of_isCoverDense,
    ← Sieve.generate_map_eq_functorPushforward]
  exact Precoverage.generate_mem_toGrothendieck (neighborhoodChange_maps_cover (.finite _ (pairIso_finiteEtale e)) R hR)

theorem siteEquivalence_dense {U V : Type*} [Category* U] [Category* V]
    (e : U ≌ V) (J : GrothendieckTopology U) (K : GrothendieckTopology V)
    [e.functor.IsContinuous J K] [e.inverse.IsContinuous K J] : e.functor.IsDenseSubsite J K where
  functorPushforward_mem_iff {X S} := by
    refine ⟨fun hs => ?_,(CoverPreserving.of_isContinuous e.functor J K).cover_preserve⟩
    have twice := (CoverPreserving.of_isContinuous e.inverse K J).cover_preserve hs
    have pulled := J.pullback_stable (e.unit.app X) twice
    rwa [Sieve.pullback_functorPushforward_equivalence_eq] at pulled

def neighborhoodSheafCongr (e : A ≅ B) (V : Type v) [Category.{w} V] :
    Sheaf (etaleTopology B) V ≌ Sheaf (etaleTopology A) V := by
  let t := (neighborhoodCongr e).op
  letI : t.functor.IsContinuous (etaleTopology B) (etaleTopology A) := neighborhoodCongr_continuous e
  letI : t.inverse.IsContinuous (etaleTopology A) (etaleTopology B) := neighborhoodCongr_continuous e.symm
  letI : t.symm.functor.IsContinuous (etaleTopology A) (etaleTopology B) := neighborhoodCongr_continuous e.symm
  letI : t.symm.inverse.IsContinuous (etaleTopology B) (etaleTopology A) := neighborhoodCongr_continuous e
  letI : t.inverse.IsDenseSubsite (etaleTopology A) (etaleTopology B) :=
    siteEquivalence_dense t.symm (etaleTopology A) (etaleTopology B)
  exact t.sheafCongr (etaleTopology B) (etaleTopology A) V

end Katz.Affinoid.TatePair
