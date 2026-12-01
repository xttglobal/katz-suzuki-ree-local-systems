/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianIntegralDomainLocal
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section
open IsLocalRing
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Nakayama and Stacks 00UW: a finite unramified local extension with
surjective residue map is a quotient of the base. -/
theorem finite_unramified_local_surjective (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [Module.Finite R S] [Algebra.FormallyUnramified R S]
    [IsLocalHom (algebraMap R S)]
    (h : Function.Surjective (algebraMap (ResidueField R) (ResidueField S))) :
    Function.Surjective (algebraMap R S) := by
  change Function.Surjective (Algebra.linearMap R S)
  rw [← LinearMap.range_eq_top, ← top_le_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _)
  rw [Ideal.smul_top_eq_map, Algebra.FormallyUnramified.map_maximalIdeal]
  rintro x -
  obtain ⟨a, ha⟩ := h (residue S x)
  obtain ⟨a, rfl⟩ := residue_surjective a
  rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply R S, ResidueField.algebraMap_eq,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at ha
  rw [← sub_sub_self (algebraMap R S a) x]
  exact sub_mem (Submodule.mem_sup_left ⟨a, rfl⟩) (Submodule.mem_sup_right ha)

/-- A residue-field point of a finite unramified local algebra forces
the structure map to be surjective. No henselianity is needed. -/
theorem finite_unramified_local_point_surjective (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [Module.Finite R S] [Algebra.FormallyUnramified R S]
    (f : S →ₐ[R] ResidueField R) : Function.Surjective (algebraMap R S) := by
  haveI := integral_domain_local_map R S
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact ⟨algebraMap R S a, f.commutes a⟩
  have hk : RingHom.ker f.toRingHom = maximalIdeal S := ker_eq_maximalIdeal _ hf
  apply finite_unramified_local_surjective R S
  intro x
  obtain ⟨s, rfl⟩ := residue_surjective x
  obtain ⟨a, ha⟩ := residue_surjective (f s)
  refine ⟨residue R a, ?_⟩
  rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply R S, ResidueField.algebraMap_eq]
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← hk]
  change f (algebraMap R S a - s) = 0
  rw [map_sub, f.commutes, show algebraMap R (ResidueField R) a = residue R a from rfl,
    ha, sub_self]

/-- If the preceding local algebra is also flat, it is the base itself. -/
theorem finite_unramified_flat_local_point_bijective (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [Module.Finite R S] [Module.Flat R S]
    [Algebra.FormallyUnramified R S] (f : S →ₐ[R] ResidueField R) :
    Function.Bijective (algebraMap R S) := by
  haveI := integral_domain_local_map R S
  haveI : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  exact ⟨FaithfulSMul.algebraMap_injective R S,
    finite_unramified_local_point_surjective R S f⟩

end Ladic
