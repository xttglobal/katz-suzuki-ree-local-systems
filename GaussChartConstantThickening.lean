/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartFormalModel
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Smooth.Basic

/-! Each level of the chart over the truncated valuation ring is the
constant family of its residue curve. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 900000

private def polynomialBaseChange (k S D : Type) [CommRing k] [CommRing S] [CommRing D]
    [Algebra k S] [Algebra k[X] D] :
    letI := Polynomial.algebra k S
    letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
    S[X] ⊗[k[X]] D ≃+* S ⊗[k] D := by
  letI := Polynomial.algebra k S
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  letI : IsScalarTower k k[X] D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Algebra.IsPushout.cancelBaseChangeAlg k S k[X] S[X] D).toRingEquiv

private theorem polynomialBaseChange_symm_tmul (k S D : Type) [CommRing k] [CommRing S] [CommRing D]
    [Algebra k S] [Algebra k[X] D] (s : S) (d : D) :
    letI := Polynomial.algebra k S
    letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
    (polynomialBaseChange k S D).symm (s ⊗ₜ[k] d) = C s ⊗ₜ[k[X]] d := by
  letI := Polynomial.algebra k S
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  letI : IsScalarTower k k[X] D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul k S k[X] S[X] D s d

variable {L k : Type} [Field L] [Field k] (v : Valuation L NNReal)

abbrev chartLevelRing (π : L) (small : v π < 1) (n : ℕ) :=
  v.valuationSubring ⧸ (Ideal.span {(⟨π,small.le⟩ : v.valuationSubring)})^n

/-- The n-th infinitesimal neighborhood of the reduced curve is
obtained by base change on the coefficient field alone. -/
def boundedChart_constant_thickening (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
    (D : Type) [CommRing D] [Algebra k[X] D] (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ) :
    letI : Algebra k (chartLevelRing v π small n) := (reducedChartConstants v c unit π small n).toAlgebra
    letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
    chartLevelRing v π small n ⊗[k] D ≃+*
      (boundedConstantPullback v c unit D ⧸ (Ideal.span {chartUniformizer v c unit D π small})^n) := by
  letI : Algebra k (chartLevelRing v π small n) := (reducedChartConstants v c unit π small n).toAlgebra
  exact (polynomialBaseChange k (chartLevelRing v π small n) D).symm.trans
    (boundedChart_thickening v c unit D π nz small n)

/-- On a simple tensor the isomorphism sends a coefficient representative
and a residue function to their product in the bounded chart. -/
theorem boundedChart_constant_thickening_tmul (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
    (D : Type) [CommRing D] [Algebra k[X] D] (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ)
    (s : v.valuationSubring) (d : D) :
    letI : Algebra k (chartLevelRing v π small n) := (reducedChartConstants v c unit π small n).toAlgebra
    letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
    letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
    boundedChart_constant_thickening v c unit D π nz small n
      ((Ideal.Quotient.mk _ s : chartLevelRing v π small n) ⊗ₜ[k] d) =
      Ideal.Quotient.mk _ ((integralGaussCoefficient v s) ⊗ₜ[k[X]] d) := by
  letI : Algebra k (chartLevelRing v π small n) := (reducedChartConstants v c unit π small n).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  have compare : integralDiscPolynomial v (C s) = integralGaussCoefficient v s := by
    apply Subtype.ext
    change polynomialUnitGaussEmbedding v ((C s).map _) = polynomialUnitGaussEmbedding v (C _)
    rw [map_C]
    rfl
  have h := boundedChart_thickening_tmul v c unit D π nz small n (C s) d
  rw [map_C, compare] at h
  simp only [boundedChart_constant_thickening, RingEquiv.trans_apply, polynomialBaseChange_symm_tmul]
  exact h

end Katz.GaussChartSpecialization
