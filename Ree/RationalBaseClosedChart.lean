/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeCurveProper
public import Ladic.IndEtaleClosedSpecialization

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Ladic Polynomial
open scoped LaurentPolynomial
namespace Ree.InfinityChart.RationalBase
variable {K : Type} [Field K] [CharP K 3]

/-- On the second affine chart the missing point of the first chart is
the zero locus of the principal coordinate ideal. -/
theorem infinity_mem_affine_iff (x : Spec (.of K[X])) :
    infinity x ∈ Set.range (affine (K := K)) ↔
      x ∉ Set.range (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span ({X} : Set K[X]))))) := by
  have hi : infinity x ∈ Set.range (affine (K := K)) ↔
      x ∈ Set.range (positive (K := K)) := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, _, hz⟩ := (binaryGluing_eq_iff
        (negative (K := K)) positive y x).mp hy
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨negative z, (binaryGluing_eq_iff
        (negative (K := K)) positive (negative z) (positive z)).mpr ⟨z, rfl, rfl⟩⟩
  rw [hi]
  change PrimeSpectrum K[X] at x
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI := laurentCoordinate_localization (K := K)
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap K[X] K[T;T⁻¹])) ↔
    x ∉ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span ({X} : Set K[X]))))
  rw [PrimeSpectrum.localization_away_comap_range K[T;T⁻¹] (X : K[X])]
  change (X : K[X]) ∉ x.asIdeal ↔
    x ∉ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span ({X} : Set K[X]))))
  rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  change (X : K[X]) ∉ x.asIdeal ↔ ¬ Ideal.span ({X} : Set K[X]) ≤ x.asIdeal
  exact not_congr (Ideal.span_singleton_le_iff_mem x.asIdeal).symm

end Ree.InfinityChart.RationalBase
