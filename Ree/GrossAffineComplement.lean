/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedStalk
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The normalization chart over k[t⁻¹] contains every point of the
proper curve except the marked point above t=0. The uniqueness uses the
constructed local normalization, not an assumed branch theorem. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

theorem affineParameter_zero_iff_marked (n : ℕ) (p : affineChart n) :
    algebraMap (PolynomialBase n) (affineNormalization n) X ∈ p.asIdeal →
      p = markedAffinePoint n := by
  intro hp
  have hb : Ideal.comap (algebraMap (PolynomialBase n) (affineNormalization n)) p.asIdeal =
      (basePrime n).asIdeal := by
    apply Eq.symm
    apply (basePrime n).isMaximal.eq_of_le
      (Ideal.IsPrime.ne_top (inferInstance :
        (Ideal.comap (algebraMap (PolynomialBase n) (affineNormalization n)) p.asIdeal).IsPrime))
    exact (Ideal.span_singleton_le_iff_mem _).mpr hp
  have hr : p ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (affineNormalization n) (valuationRing n))) := by
    rw [PrimeSpectrum.localization_comap_range (valuationRing n)
      (Algebra.algebraMapSubmonoid (affineNormalization n) (basePrime n).asIdeal.primeCompl)]
    apply Set.disjoint_left.mpr
    rintro x ⟨b, hb', rfl⟩ hp'
    exact hb' (hb ▸ hp')
  obtain ⟨q, hq⟩ := hr
  have ht : algebraMap (affineNormalization n) (valuationRing n)
      (algebraMap (PolynomialBase n) (affineNormalization n) X) ∈ q.asIdeal := by
    change algebraMap (PolynomialBase n) (affineNormalization n) X ∈
      (PrimeSpectrum.comap (algebraMap (affineNormalization n) (valuationRing n)) q).asIdeal
    rw [hq]
    exact hp
  have ht0 : algebraMap (affineNormalization n) (valuationRing n)
      (algebraMap (PolynomialBase n) (affineNormalization n) X) ≠ 0 := by
    intro he
    have he' := congrArg (fun x : valuationRing n => (x : embeddedField n)) he
    change algebraMap (PolynomialBase n) (embeddedField n) X = 0 at he'
    have hi : Function.Injective (algebraMap (PolynomialBase n) (embeddedField n)) :=
      Module.isTorsionFree_iff_algebraMap_injective.mp (polynomialField_torsionFree n)
    exact Polynomial.X_ne_zero (hi (he'.trans (map_zero _).symm))
  have hq0 : q.asIdeal ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at ht
    exact ht0 ht
  have hqm : q = IsLocalRing.closedPoint (valuationRing n) :=
    PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (q.isPrime.isMaximal hq0))
  rw [hqm] at hq
  exact hq.symm

theorem ne_marked_mem_infinity_chart (n : ℕ) (z : gluedScheme n)
    (hz : z ≠ markedPoint n) : z ∈ Set.range (infinityToGlued n) := by
  rcases gluedScheme_covered n z with ⟨p, rfl⟩ | h
  · have hp : algebraMap (PolynomialBase n) (affineNormalization n) X ∉ p.asIdeal := by
      intro he
      exact hz (congrArg (affineToGlued n) (affineParameter_zero_iff_marked n p he))
    have hr : p ∈ Set.range (overlapToAffine n) := by
      change p ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (affineNormalization n) (overlapNormalization n)))
      rw [PrimeSpectrum.localization_away_comap_range (overlapNormalization n)
        (algebraMap (PolynomialBase n) (affineNormalization n) X)]
      exact hp
    obtain ⟨w, rfl⟩ := hr
    refine ⟨overlapToInfinity n w, ?_⟩
    exact (congrArg (fun k : overlapScheme n ⟶ gluedScheme n => k w)
      (pushout.condition (f := overlapToAffine n) (g := overlapToInfinity n))).symm
  · exact h

end Ree.RationalEquationField
