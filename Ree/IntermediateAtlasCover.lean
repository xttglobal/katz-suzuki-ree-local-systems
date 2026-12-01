/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateCoordinateAtlas

/-! The four coordinate domains cover the entire rational source: P and Q have no
common zero, and the two source coordinate charts cover infinity. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeIntermediateAtlas_denominators_cover (n : ℕ) (s : Bool)
    (p : PrimeSpectrum (PolynomialBase n)) :
    ∃ t : Bool, (reeIntermediateAtlasCoordinate n s t).denom ∉ p.asIdeal := by
  obtain (h | h) := Ladic.rationalDenominators_prime_cover
    (reeIntermediateAtlasCoordinate n s false)
    (reeIntermediateAtlasCoordinate_ne_zero n s false) p
  · exact ⟨false, h⟩
  · exact ⟨true, by rwa [reeIntermediateAtlasCoordinate_reciprocal]⟩

theorem reeIntermediateAtlas_covered (n : ℕ) (z : gluedBaseScheme n) :
    ∃ s t : Bool, ∃ x, reeIntermediateAtlasSource n s t x = z := by
  obtain ⟨s, p, hp⟩ := baseCoordinateChart_covered n z
  obtain ⟨t, ht⟩ := reeIntermediateAtlas_denominators_cover n s p
  have hmem : p ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (PolynomialBase n) (reeIntermediateAtlasRing n s t))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ (reeIntermediateAtlasCoordinate n s t).denom]
    exact ht
  obtain ⟨x, hx⟩ := hmem
  refine ⟨s, t, x, ?_⟩
  change baseCoordinateChart n s
    (PrimeSpectrum.comap (algebraMap (PolynomialBase n) (reeIntermediateAtlasRing n s t)) x) = z
  rw [hx, hp]

end Ree.RationalEquationField
