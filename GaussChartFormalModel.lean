/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartAdicComplete
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Finite-level rings of the constant chart models, with their
coefficient and coordinate maps. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 900000
variable {L k : Type} [Field L] [Field k] (v : Valuation L NNReal)

def chartConstantLift (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1) :
    k →+* v.valuationSubring :=
  c.codRestrict v.valuationSubring.toSubring fun x => by
    by_cases hx : x = 0
    · subst x; simp
    · exact (unit _ hx).le

theorem gauss_disc_thickening_onPolynomial (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ)
    (p : v.valuationSubring[X]) :
    gauss_disc_thickening v π nz small n (p.map (Ideal.Quotient.mk _)) =
      Ideal.Quotient.mk _ (integralDiscPolynomial v p) := by
  simp only [gauss_disc_thickening, RingEquiv.trans_apply, Ideal.polynomialQuotientEquivQuotientPolynomial_map_mk]
  rfl

private abbrev coefficientQuotient (π : L) (small : v π < 1) (n : ℕ) :=
  v.valuationSubring ⧸ (Ideal.span {(⟨π,small.le⟩ : v.valuationSubring)})^n

def reducedChartConstants (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
    (π : L) (small : v π < 1) (n : ℕ) : k →+* coefficientQuotient v π small n :=
  (Ideal.Quotient.mk _).comp (chartConstantLift v c unit)

private abbrev polynomialMapAlgebra {R S : Type} [CommRing R] [CommRing S] (c : R →+* S) :
    Algebra R[X] S[X] := (mapRingHom c).toAlgebra

def gauss_thickening_over_line (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
    (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ) :
    letI := polynomialMapAlgebra (reducedChartConstants v c unit π small n)
    letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
    (coefficientQuotient v π small n)[X] ≃ₐ[k[X]]
      integralGauss v ⧸ (Ideal.span {gaussUniformizer v π small})^n := by
  letI := polynomialMapAlgebra (reducedChartConstants v c unit π small n)
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  refine { gauss_disc_thickening v π nz small n with commutes' := fun p => ?_ }
  change gauss_disc_thickening v π nz small n (p.map _) =
    Ideal.Quotient.mk _ (integralGaussConstants v c unit p)
  rw [show p.map (reducedChartConstants v c unit π small n) =
      (p.map (chartConstantLift v c unit)).map (Ideal.Quotient.mk _) from (map_map ..).symm,
    gauss_disc_thickening_onPolynomial]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  change polynomialUnitGaussEmbedding v ((p.map (chartConstantLift v c unit)).map v.valuationSubring.subtype) =
    polynomialUnitGaussEmbedding v (p.map c)
  rw [map_map]
  rfl

private def tensorCongrLeft {R A C : Type} (D : Type) [CommRing R] [CommRing A] [CommRing C]
    [CommRing D] [Algebra R A] [Algebra R C] [Algebra R D] (e : A ≃ₐ[R] C) :
    A ⊗[R] D ≃+* C ⊗[R] D :=
  (Algebra.TensorProduct.congr e (AlgEquiv.refl : D ≃ₐ[R] D)).toRingEquiv

private def tensorLeftQuotient (R A D : Type) [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] [Algebra R D] (I : Ideal A) :
    (A ⧸ I) ⊗[R] D ≃+* (A ⊗[R] D) ⧸ I.map (algebraMap A (A ⊗[R] D)) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := R) R D A I).toRingEquiv

/-- The n-th thickening of the full bounded tensor product is the base
change of its residue algebra along the polynomial coefficient inclusion. -/
def boundedChart_thickening (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
    (D : Type) [CommRing D] [Algebra k[X] D] (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ) :
    letI := polynomialMapAlgebra (reducedChartConstants v c unit π small n)
    (coefficientQuotient v π small n)[X] ⊗[k[X]] D ≃+*
      (boundedConstantPullback v c unit D ⧸ (Ideal.span {chartUniformizer v c unit D π small})^n) := by
  letI := polynomialMapAlgebra (reducedChartConstants v c unit π small n)
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  let B := integralGauss v ⊗[k[X]] D
  let I := (Ideal.span {gaussUniformizer v π small})^n
  let a := gauss_thickening_over_line v c unit π nz small n
  let b := tensorCongrLeft (R := k[X]) (A := (coefficientQuotient v π small n)[X])
    (C := integralGauss v ⧸ I) D a
  let q := tensorLeftQuotient k[X] (integralGauss v) D I
  have mapped : I.map (algebraMap (integralGauss v) B) = (Ideal.span {chartUniformizer v c unit D π small})^n := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    rfl
  exact b.trans (q.trans (Ideal.quotEquivOfEq mapped))

/-- The finite-level identification carries lifted polynomial tensors to
their images under the coefficient inclusion and reduction. -/
theorem boundedChart_thickening_tmul (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
    (D : Type) [CommRing D] [Algebra k[X] D] (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ)
    (p : v.valuationSubring[X]) (d : D) :
    letI := polynomialMapAlgebra (reducedChartConstants v c unit π small n)
    letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
    boundedChart_thickening v c unit D π nz small n
      (p.map (Ideal.Quotient.mk _) ⊗ₜ[k[X]] d) =
      Ideal.Quotient.mk _ (integralDiscPolynomial v p ⊗ₜ[k[X]] d) := by
  letI := polynomialMapAlgebra (reducedChartConstants v c unit π small n)
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  change _ = _
  simp only [boundedChart_thickening, RingEquiv.trans_apply, tensorCongrLeft,
    AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_algHom]
  erw [show (gauss_thickening_over_line v c unit π nz small n) (p.map (Ideal.Quotient.mk _)) =
      Ideal.Quotient.mk _ (integralDiscPolynomial v p) from gauss_disc_thickening_onPolynomial v π nz small n p]
  rfl

end Katz.GaussChartSpecialization
