/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartGenericOpen
import Mathlib.RingTheory.Localization.Away.Basic

/-! The Tate ring topology on B[1/π]. Its neighborhoods of zero are
the images of πⁿB; the bounded ring maps continuously to the localization. -/
noncomputable section
namespace Katz.FormalSpecialization
set_option quotPrecheck false
open Topology
open scoped Pointwise
variable {R : Type*} [CommRing R] (π : R) (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away π T]
local notation "J" => Ideal.span {π}
local notation "ι" => algebraMap R T

def tateLattice (n : ℕ) : AddSubgroup T :=
  ((J ^ n).toAddSubgroup).map (ι).toAddMonoidHom

theorem mem_tateLattice (n : ℕ) (x : T) :
    x ∈ tateLattice π T n ↔ ∃ b : R, ι (π^n*b) = x := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,h⟩ := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_pow π n) ▸ ha)
    exact ⟨b,congrArg ι h.symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨_,(Ideal.span_singleton_pow π n).symm ▸ Ideal.mem_span_singleton.mpr (dvd_mul_right ..),rfl⟩

include π in
def tateBasis : RingSubgroupsBasis (tateLattice π T) := by
  apply RingSubgroupsBasis.of_comm
  · intro i j
    exact ⟨max i j, fun x ⟨a,ha,eq⟩ => ⟨⟨a,Ideal.pow_le_pow_right (le_max_left i j) ha,eq⟩,
      ⟨a,Ideal.pow_le_pow_right (le_max_right i j) ha,eq⟩⟩⟩
  · intro i
    refine ⟨i,?_⟩
    rintro _ ⟨x,⟨a,ha,rfl⟩,y,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a*b,(J^i).mul_mem_left a hb,map_mul ι _ _⟩
  · intro x i
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj π x
    refine ⟨n+i,?_⟩
    intro y hy
    obtain ⟨b,hb⟩ := (mem_tateLattice π T (n+i) _).mp hy
    apply (mem_tateLattice π T i _).mpr
    refine ⟨a*b,?_⟩
    change ι (π^i*(a*b)) = x*y
    rw [← hb,pow_add,map_mul,map_mul,map_mul,map_mul,← ha]
    simp only [map_pow]
    ring

abbrev tateTopology := (tateBasis π T).topology

theorem continuous_tateMap [TopologicalSpace R] (adic : IsAdic (Ideal.span {π})) :
    @Continuous R T _ (tateTopology π T) ι := by
  letI := tateTopology π T
  letI := (tateBasis π T).toRingFilterBasis.isTopologicalRing
  letI : IsTopologicalRing R := by
    rw [adic]
    exact (J).ringFilterBasis.isTopologicalRing
  apply continuous_of_continuousAt_zero ι
  rw [ContinuousAt,map_zero]
  apply (adic.hasBasis_nhds_zero.tendsto_iff (tateBasis π T).hasBasis_nhds_zero).mpr
  intro n _
  exact ⟨n,trivial,fun x hx => ⟨x,hx,rfl⟩⟩

theorem tateMap_range_open :
    @IsOpen T (tateTopology π T) (Set.range ι) := by
  letI := tateTopology π T
  have hr : Set.range ι = (tateLattice π T 0 : Set T) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe,mem_tateLattice,pow_zero,one_mul]
  rw [hr]
  exact ((tateBasis π T).openAddSubgroup 0).isOpen

end Katz.FormalSpecialization
