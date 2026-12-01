/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleClosedNeighborhoodCover

/-! # Refining affine maps along a closed subset

The vanishing ideal of the inverse image defines a localization
refinement. It retains the closed part of the image, and every source
point specializes to a point mapping into that part. Flatness then turns
coverage of the closed part into joint surjectivity. A nonempty refined
source cannot map over the base into a disjoint scheme. These are the
geometric steps in Stacks Lemma 61.26.3 (tag 09AG).
-/

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace Ladic

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (f : Spec A ⟶ X) (Z : Set X)

def affineClosedRefinementIdeal : Ideal A :=
  PrimeSpectrum.vanishingIdeal (f ⁻¹' Z)

theorem affineClosedRefinementIdeal_zeroLocus (hZ : IsClosed Z) :
    PrimeSpectrum.zeroLocus (affineClosedRefinementIdeal f Z : Set A) = f ⁻¹' Z := by
  rw [affineClosedRefinementIdeal, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  exact (hZ.preimage f.continuous).closure_eq

def affineClosedRefinementScheme : Scheme.{u} :=
  closedNeighborhoodScheme (affineClosedRefinementIdeal f Z)

instance affineClosedRefinementScheme_isAffine : IsAffine (affineClosedRefinementScheme f Z) :=
  closedNeighborhoodScheme_isAffine _

def affineClosedRefinementInclusion : affineClosedRefinementScheme f Z ⟶ Spec A :=
  closedNeighborhoodInclusion (affineClosedRefinementIdeal f Z)

instance affineClosedRefinementInclusion_weaklyEtale :
    WeaklyEtale (affineClosedRefinementInclusion f Z) :=
  closedNeighborhoodInclusion_weaklyEtale _

def affineClosedRefinementMap : affineClosedRefinementScheme f Z ⟶ X :=
  affineClosedRefinementInclusion f Z ≫ f

instance affineClosedRefinementMap_weaklyEtale [WeaklyEtale f] :
    WeaklyEtale (affineClosedRefinementMap f Z) := by
  unfold affineClosedRefinementMap
  infer_instance

theorem affineClosedRefinementInclusion_range (hZ : IsClosed Z) :
    Set.range (affineClosedRefinementInclusion f Z) =
      {p | ∃ q, f q ∈ Z ∧ p ⤳ q} := by
  change Set.range (PrimeSpectrum.comap
    (algebraMap A (ClosedNeighborhood (affineClosedRefinementIdeal f Z)))) = _
  rw [closedNeighborhood_spectrum_range_specializes, affineClosedRefinementIdeal_zeroLocus f Z hZ]
  rfl

/-- The refinement retains every point of the original image lying in the closed subset. -/
theorem affineClosedRefinementMap_covers_closed {p : X} (hp : p ∈ Z)
    (hf : p ∈ Set.range f) : p ∈ Set.range (affineClosedRefinementMap f Z) := by
  obtain ⟨q, rfl⟩ := hf
  have hq : q ∈ Set.range (affineClosedRefinementInclusion f Z) := by
    change q ∈ Set.range (PrimeSpectrum.comap
      (algebraMap A (ClosedNeighborhood (affineClosedRefinementIdeal f Z))))
    rw [closedNeighborhood_spectrum_range_specializes]
    exact ⟨q, PrimeSpectrum.subset_zeroLocus_vanishingIdeal (f ⁻¹' Z) hp, specializes_refl q⟩
  obtain ⟨r, hr⟩ := hq
  exact ⟨r, by change f (affineClosedRefinementInclusion f Z r) = f q; rw [hr]⟩

/-- Every point in the new source specializes to a point mapping into the closed subset. -/
theorem affineClosedRefinement_specializes (hZ : IsClosed Z)
    (p : affineClosedRefinementScheme f Z) :
    ∃ q : affineClosedRefinementScheme f Z, affineClosedRefinementMap f Z q ∈ Z ∧ p ⤳ q := by
  obtain ⟨q, hq, hpq⟩ := closedNeighborhood_specializes_to_closed
    (affineClosedRefinementIdeal f Z) p
  refine ⟨q, ?_, hpq⟩
  have hq' : affineClosedRefinementInclusion f Z q ∈
      PrimeSpectrum.zeroLocus (affineClosedRefinementIdeal f Z : Set A) := by
    change affineClosedRefinementIdeal f Z ≤ q.asIdeal.comap
      (algebraMap A (ClosedNeighborhood (affineClosedRefinementIdeal f Z)))
    exact Ideal.map_le_iff_le_comap.mp hq
  rw [affineClosedRefinementIdeal_zeroLocus f Z hZ] at hq'
  exact hq'

/-- Covering the closed part suffices for a flat family when all points specialize to it. -/
theorem flat_family_jointlySurjective_of_specializes {ι : Type v} {Y : ι → Scheme.{u}}
    (g : ∀ i, Y i ⟶ X) [∀ i, Flat (g i)] (Z : Set X)
    (hsp : ∀ p : X, ∃ q ∈ Z, p ⤳ q)
    (hZ : ∀ q ∈ Z, ∃ i, q ∈ Set.range (g i)) :
    ∀ p : X, ∃ i, p ∈ Set.range (g i) := by
  intro p
  obtain ⟨q, hq, hpq⟩ := hsp p
  obtain ⟨i, y, hy⟩ := hZ q hq
  obtain ⟨y', _, hy'⟩ := Flat.generalizingMap (g i) (hy.symm ▸ hpq)
  exact ⟨i, y', hy'⟩

/-- A nonempty specializing neighborhood cannot factor through a disjoint scheme. -/
theorem affineClosedRefinement_no_factor {U : Scheme.{u}} (j : U ⟶ X)
    (hZ : IsClosed Z) (hdis : Disjoint (Set.range j) Z)
    [Nonempty (affineClosedRefinementScheme f Z)]
    (g : affineClosedRefinementScheme f Z ⟶ U) : g ≫ j ≠ affineClosedRefinementMap f Z := by
  intro h
  obtain ⟨q, hq, _⟩ := affineClosedRefinement_specializes f Z hZ (Classical.arbitrary _)
  exact Set.disjoint_left.mp hdis ⟨g q, by rw [← h]; rfl⟩ hq

end Ladic
