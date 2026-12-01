/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleClosedNeighborhoodCover
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # Affine weak contractibility and specializing sources

The defining property is splitting of every surjective affine weakly
étale map (Stacks Definition 61.11.1). Finite affine covering families
then have a section to their scheme coproduct. A specializing source
factors through an open immersion when its closed part does. This does
not construct weakly contractible covers.
-/

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace Ladic

/-- An affine scheme for which every surjective affine weakly étale map has a section.
This is the affine-scheme formulation of Stacks Definition 61.11.1. -/
class AffineWeaklyContractible (X : Scheme.{u}) : Prop extends IsAffine X where
  section_exists : ∀ {Y : Scheme.{u}} [IsAffine Y] (p : Y ⟶ X) [WeaklyEtale p],
    Function.Surjective p → ∃ s : X ⟶ Y, s ≫ p = 𝟙 X

/-- The empty affine scheme satisfies the splitting property, including empty covers. -/
instance affineWeaklyContractible_initial : AffineWeaklyContractible (⊥_ Scheme.{u}) where
  section_exists := by
    intro Y hY p hp hsurj
    exact ⟨initial.to _, initialIsInitial.hom_ext _ _⟩

variable {X : Scheme.{u}}

/-- A finite affine weakly étale covering family admits a section to its coproduct. -/
theorem affineWeaklyContractible_split_finite_cover [AffineWeaklyContractible X]
    {ι : Type v} [Finite ι] (Y : ι → Scheme.{u}) [∀ i, IsAffine (Y i)]
    (p : ∀ i, Y i ⟶ X) [∀ i, WeaklyEtale (p i)]
    (hp : ∀ x : X, ∃ i, x ∈ Set.range (p i)) :
    ∃ s : X ⟶ ∐ Y, s ≫ Sigma.desc p = 𝟙 X := by
  haveI : WeaklyEtale (Sigma.desc p) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @WeaklyEtale) (fun _ => inferInstance)
  apply AffineWeaklyContractible.section_exists
  intro x
  obtain ⟨i, y, hy⟩ := hp x
  refine ⟨Sigma.ι Y i y, ?_⟩
  simpa only [← Scheme.Hom.comp_apply, Sigma.ι_desc] using hy

/-- A map from a specializing source lands in an open subscheme as soon as its closed part does. -/
theorem range_subset_open_of_specializes {Y U : Scheme.{u}}
    (g : Y ⟶ X) (j : U ⟶ X) [IsOpenImmersion j] (Z : Set Y)
    (hsp : ∀ p : Y, ∃ q ∈ Z, p ⤳ q)
    (hZ : ∀ q ∈ Z, g q ∈ Set.range j) :
    Set.range g ⊆ Set.range j := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq, hpq⟩ := hsp p
  exact (hpq.map g.continuous).mem_open (IsOpenImmersion.isOpen_range j) (hZ q hq)

/-- The corresponding factorization is through the open immersion. -/
theorem exists_unique_factor_open_of_specializes {Y U : Scheme.{u}}
    (g : Y ⟶ X) (j : U ⟶ X) [IsOpenImmersion j] (Z : Set Y)
    (hsp : ∀ p : Y, ∃ q ∈ Z, p ⤳ q)
    (hZ : ∀ q ∈ Z, g q ∈ Set.range j) :
    ∃! s : Y ⟶ U, s ≫ j = g := by
  have h := range_subset_open_of_specializes g j Z hsp hZ
  exact ⟨IsOpenImmersion.lift j g h, IsOpenImmersion.lift_fac j g h,
    fun s hs => (cancel_mono j).mp (hs.trans (IsOpenImmersion.lift_fac j g h).symm)⟩

end Ladic
