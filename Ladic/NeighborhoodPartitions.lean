/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodFactorPoints
public import Ladic.HenselianCoverFactors

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A complete orthogonal partition lifts through neighborhood evaluation.
Surjectivity on all elements of the target is not needed. -/
theorem etaleNeighborhoodEvaluation_completeOrthogonal_lift (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type u} [Fintype ι] (e : ι → S) (he : CompleteOrthogonalIdempotents e) :
    ∃ d : ι → etaleNeighborhoodColimit R S, CompleteOrthogonalIdempotents d ∧
      ∀ i, (etaleNeighborhoodEvaluation R S).hom (d i) = e i := by
  classical
  let ev := (etaleNeighborhoodEvaluation R S).hom
  choose d hd hde using fun i => etaleNeighborhoodEvaluation_lift_idempotent R S (e i) (he.idem i)
  change ∀ i, ev (d i) = e i at hde
  have ho : OrthogonalIdempotents d := ⟨hd, by
    intro i j hij
    apply etaleNeighborhoodEvaluation_idempotents_injective R S _ _
      ((hd i).mul (hd j)) IsIdempotentElem.zero
    change ev (d i * d j) = ev 0
    rw [map_mul, hde i, hde j, map_zero]
    exact he.ortho hij⟩
  refine ⟨d, ⟨ho, ?_⟩, hde⟩
  apply etaleNeighborhoodEvaluation_idempotents_injective R S _ _
    ho.isIdempotentElem_sum IsIdempotentElem.one
  change ev (∑ i, d i) = ev 1
  simp only [map_sum, hde, he.complete, map_one]

/-- A split open cover of the target has a subordinate partition lifted
to the neighborhood ring. -/
theorem etaleNeighborhoodEvaluation_cover_partition (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (hS : HasSplitOpenCovers (PrimeSpectrum S)) {ι : Type u}
    (U : ι → Set (PrimeSpectrum S)) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ t : Finset ι, ∃ d : t → etaleNeighborhoodColimit R S,
      CompleteOrthogonalIdempotents d ∧ ∀ i,
        (PrimeSpectrum.basicOpen ((etaleNeighborhoodEvaluation R S).hom (d i)) :
          Set (PrimeSpectrum S)) ⊆ U i.1 := by
  obtain ⟨t, e, he, hs⟩ := splitCover_idempotent_refinement S hS U hU hc
  obtain ⟨d, hd, hde⟩ := etaleNeighborhoodEvaluation_completeOrthogonal_lift R S e he
  refine ⟨t, d, hd, ?_⟩
  intro i
  rw [hde i]
  exact hs i

end Ladic
