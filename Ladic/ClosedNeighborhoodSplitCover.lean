/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ClosedNeighborhoodWeakContractible
public import Ladic.SplitCoverAffineScheme
public import Ladic.SplitCoverQuotientNeighborhood

@[expose] public section
open CategoryTheory
universe u
namespace Ladic

/-- Stacks 61.11.7: localization around a finitely generated closed subset
preserves splitting of all faithfully flat weakly étale covers. -/
theorem closedNeighborhood_splitCovers (R : Type u) [CommRing R]
    (hR : HasSplitWeaklyEtaleCovers R) (I : Ideal R) (hI : I.FG) :
    HasSplitWeaklyEtaleCovers (ClosedNeighborhood I) := by
  letI := affineWeaklyContractible_spec_of_splitCovers R hR
  letI : AffineWeaklyContractible
      (AlgebraicGeometry.Spec (CommRingCat.of (ClosedNeighborhood I))) :=
    closedNeighborhood_affineWeaklyContractible_of_fg I hI
  exact splitCovers_of_affineWeaklyContractible_spec (ClosedNeighborhood I)

/-- The closed-neighborhood localization is already henselized along its
closed fiber when the original affine ring splits covers. -/
noncomputable def splitCoverClosedNeighborhoodHenselizationIso
    (R : Type u) [CommRing R] (hR : HasSplitWeaklyEtaleCovers R)
    (I : Ideal R) (hI : I.FG) :
    let S := ClosedNeighborhood I
    let J := I.map (algebraMap R S)
    etaleNeighborhoodColimit S (S ⧸ J) ≅ CommAlgCat.of S S :=
  splitCoverQuotientNeighborhoodIso (ClosedNeighborhood I)
    (closedNeighborhood_splitCovers R hR I hI) _ (closedNeighborhood_map_le_jacobson I)

end Ladic
