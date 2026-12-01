/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ClosedNeighborhood
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace Ladic

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The affine scheme of generizations of the closed subscheme `V(I)`. -/
def closedNeighborhoodScheme : Scheme.{u} := Spec (CommRingCat.of (ClosedNeighborhood I))

instance closedNeighborhoodScheme_isAffine : IsAffine (closedNeighborhoodScheme I) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (ClosedNeighborhood I))))

def closedNeighborhoodInclusion : closedNeighborhoodScheme I ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (ClosedNeighborhood I)))

instance closedNeighborhoodInclusion_isPreimmersion :
    IsPreimmersion (closedNeighborhoodInclusion I) :=
  IsPreimmersion.of_isLocalization (closedNeighborhoodSubmonoid I)

instance closedNeighborhoodInclusion_flat : Flat (closedNeighborhoodInclusion I) := by
  apply Flat.SpecMap_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (ClosedNeighborhood I) (closedNeighborhoodSubmonoid I))

instance closedNeighborhoodInclusion_weaklyEtale : WeaklyEtale (closedNeighborhoodInclusion I) where

def closedNeighborhoodProetale : (Spec (CommRingCat.of A)).ProEt :=
  ProEt.mk (closedNeighborhoodInclusion I)

def closedNeighborhoodClosedInclusion :
    Spec (CommRingCat.of (A ⧸ I)) ⟶ closedNeighborhoodScheme I :=
  Spec.map (CommRingCat.ofHom (closedNeighborhoodProjection I))

instance closedNeighborhoodClosedInclusion_isClosedImmersion :
    IsClosedImmersion (closedNeighborhoodClosedInclusion I) :=
  IsClosedImmersion.spec_of_surjective _ (closedNeighborhoodProjection_surjective I)

@[reassoc (attr := simp)]
theorem closedNeighborhoodClosedInclusion_comp :
    closedNeighborhoodClosedInclusion I ≫ closedNeighborhoodInclusion I =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact closedNeighborhoodProjection_algebraMap I a

theorem closedNeighborhoodInclusion_range :
    Set.range (closedNeighborhoodInclusion I) =
      {p | ∃ q : PrimeSpectrum A, p ≤ q ∧ I ≤ q.asIdeal} :=
  closedNeighborhood_spectrum_range I

theorem closedNeighborhoodClosedInclusion_range :
    Set.range (closedNeighborhoodClosedInclusion I) =
      PrimeSpectrum.zeroLocus
        (I.map (algebraMap A (ClosedNeighborhood I)) : Set (ClosedNeighborhood I)) := by
  change Set.range (PrimeSpectrum.comap (closedNeighborhoodProjection I)) = _
  rw [_root_.range_comap_of_surjective _ (closedNeighborhoodProjection I)
      (closedNeighborhoodProjection_surjective I),
    closedNeighborhoodProjection_ker]

theorem closedNeighborhoodScheme_specializes_to_closed (p : closedNeighborhoodScheme I) :
    ∃ q ∈ Set.range (closedNeighborhoodClosedInclusion I), p ⤳ q := by
  rw [closedNeighborhoodClosedInclusion_range]
  exact closedNeighborhood_specializes_to_closed I p

end Ladic
