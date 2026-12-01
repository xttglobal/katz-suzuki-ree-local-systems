/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ClosedNeighborhoodSplitCover
public import Ladic.HenselianSplitCover
public import Ladic.SplitCoverStability
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public section
universe u
namespace Ladic

/-- The closed-immersion case of finite-presentation stability: any finitely
generated quotient of a split-cover ring again splits weakly étale covers.
Localize around the closed subset, then use its Jacobson quotient. -/
theorem splitCovers_quotient_of_fg (R : Type u) [CommRing R]
    (hR : HasSplitWeaklyEtaleCovers R) (I : Ideal R) (hI : I.FG) :
    HasSplitWeaklyEtaleCovers (R ⧸ I) := by
  have hS := closedNeighborhood_splitCovers R hR I hI
  have hQ := splitCovers_quotient_of_le_jacobson (ClosedNeighborhood I) hS
    (I.map (algebraMap R (ClosedNeighborhood I))) (closedNeighborhood_map_le_jacobson I)
  exact splitWeaklyEtaleCovers_of_ringEquiv (closedNeighborhoodQuotientIso I).symm.toRingEquiv hQ

/-- The acyclic affine cover remains a split-cover ring on the closed fiber
of every finitely presented closed immersion of the base. -/
theorem wStrictCover_closedFiber_splitCovers (R : Type u) [CommRing R]
    (I : Ideal R) (hI : I.FG) :
    HasSplitWeaklyEtaleCovers
      ((wStrictCover R) ⧸ I.map (algebraMap R (wStrictCover R))) :=
  splitCovers_quotient_of_fg (wStrictCover R) (wStrictCover_splitCovers R)
    (I.map (algebraMap R (wStrictCover R))) (hI.map _)

end Ladic
