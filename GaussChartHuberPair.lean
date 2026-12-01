/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartIntegralPlus
import «Adic spaces».HuberRings
import «Adic spaces».AffinoidRings
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! For a principal adic ring R, its localization T=R[1/π], with the
lattice topology, is a Tate ring. The integral closure of R in T is an
open, integrally closed subring of power-bounded elements, so this gives
a Huber pair on the generic fiber of every bounded chart. -/
noncomputable section
namespace Katz.FormalSpecialization
open ValuationSpectrum Topology
open scoped Pointwise
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] (π : R) (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away π T]
local notation "ι" => algebraMap R T
local notation "latticeRing" => (algebraMap R T).range
local notation "p" => (⟨ι π,π,rfl⟩ : latticeRing)
local notation "J" => Ideal.span {p}

private theorem lattice_preimage (n : ℕ) :
    ((J^n : Ideal latticeRing) : Set latticeRing) = Subtype.val ⁻¹' (tateLattice π T n : Set T) := by
  ext z
  rw [Ideal.span_singleton_pow]
  change z ∈ Ideal.span {p^n} ↔ z.val ∈ tateLattice π T n
  rw [Ideal.mem_span_singleton,mem_tateLattice]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨a,ha⟩ := b.property
    exact ⟨a,by rw [map_mul,map_pow,ha]; exact (congrArg Subtype.val h).symm⟩
  · rintro ⟨a,ha⟩
    refine ⟨⟨ι a,a,rfl⟩,Subtype.ext ?_⟩
    change z.val = (ι π)^n * ι a
    simpa only [map_mul,map_pow] using ha.symm

def principalTatePair : letI := tateTopology π T; PairOfDefinition T := by
  letI := tateTopology π T
  letI := (tateBasis π T).toRingFilterBasis.isTopologicalRing
  refine ⟨latticeRing,J,tateMap_range_open π T,Submodule.fg_span_singleton _,isAdic_iff.mpr ⟨?_,?_⟩⟩
  · intro n
    rw [lattice_preimage]
    exact ((tateBasis π T).openAddSubgroup n).isOpen.preimage continuous_subtype_val
  · intro s hs
    rw [nhds_subtype] at hs
    obtain ⟨n,_,h⟩ := ((tateBasis π T).hasBasis_nhds_zero.comap (Subtype.val : latticeRing → T)).mem_iff.mp
      (show s ∈ Filter.comap (Subtype.val : latticeRing → T) (𝓝 (0:T)) from hs)
    refine ⟨n,?_⟩
    rw [lattice_preimage]
    exact h

theorem principalTate_isTateRing : letI := tateTopology π T; IsTateRing T := by
  letI := tateTopology π T
  letI := (tateBasis π T).toRingFilterBasis.isTopologicalRing
  let P := principalTatePair π T
  refine { exists_pairOfDefinition := ⟨P⟩, exists_topologicallyNilpotent_unit := ?_ }
  obtain ⟨u,hu⟩ := IsLocalization.Away.algebraMap_isUnit π (S := T)
  exact ⟨u,hu ▸ P.isTopologicallyNilpotent_of_mem (a := p) (Ideal.subset_span (Set.mem_singleton _))⟩

theorem principalTate_integralElements :
    letI := tateTopology π T
    IsRingOfIntegralElements (integralClosure R T).toSubring := by
  letI := tateTopology π T
  letI := (tateBasis π T).toRingFilterBasis.isTopologicalRing
  let P := principalTatePair π T
  constructor
  · apply (integralClosure R T).toSubring.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
    apply Filter.mem_of_superset ((tateMap_range_open π T).mem_nhds ⟨0,map_zero _⟩)
    rintro _ ⟨x,rfl⟩
    exact isIntegral_algebraMap
  · intro x hx
    exact Subring.isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn (integralClosure R T).toSubring T) hx
  · intro x hx
    apply P.isBounded_A₀.isPowerBounded_of_isIntegral
    exact IsIntegral.map_of_comp_eq (algebraMap R T).rangeRestrict (RingHom.id T) (RingHom.ext fun _ => rfl) hx

end Katz.FormalSpecialization
