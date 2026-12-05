/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiChartImage.ChartScalars

/-! # Chart lifts from integral algebras over the disc coordinate

`discCoord v c r : O[X] → L[X]` writes the disc coordinate `w` of the disc
`x = c + r w` as the polynomial `(x − c)/r`, with integral coefficients.

If `R` is an integral `O[X]`-algebra and `ψ : R → A` is compatible with
`discCoord`, then every chart value of `ψ` is integral over the integral Gauss
ring `O⟨w⟩`. Hence (`chartFactory`) `ψ` lifts through the generic map of the
canonical chart model with Witt residue algebra, for every chosen comparison
(`discChartLift`). Small scalars reduce to zero by `canonical_reduce_algebraMap` and
`gaussReduce_of_norm_lt_one` (`ChartModelFacts.lean`). -/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Katz.GaussChartSpecialization Suzuki Suzuki.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

section Coordinates
variable {L : Type} [Field L] (v : Valuation L NNReal) (c : L) (r : Lˣ)

local notation "O" => v.valuationSubring

/-- The disc coordinate `w = (x − c)/r`, from integral polynomials in `w`. -/
def discCoord : O[X] →+* L[X] :=
  (aeval (C ((r : L)⁻¹) * (X - C c))).toRingHom.comp (Polynomial.mapRingHom v.valuationSubring.subtype)

/-- Integral polynomials in `w`, inside the integral Gauss ring. -/
def integralPolynomial : O[X] →+* integralGauss v :=
  ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom v.valuationSubring.subtype)).codRestrict
    (integralGauss v) (fun p => by
      change ‖polynomialUnitGaussEmbedding v (p.map v.valuationSubring.subtype)‖ ≤ 1
      rw [polynomialUnitGaussEmbedding_norm_le_one_iff]
      intro i
      rw [Polynomial.coeff_map]
      exact (p.coeff i).property)

theorem coordinate_discCoord :
    (coordinate v c r).comp (discCoord v c r) =
      (integralGauss v).subtype.comp (integralPolynomial v) := by
  apply Polynomial.ringHom_ext
  · intro o
    simp [discCoord, integralPolynomial, coordinate]
  · simp only [discCoord, integralPolynomial, coordinate, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_X, map_mul, aeval_C, map_sub, Subring.coe_subtype, RingHom.codRestrict_apply]
    rw [← map_sub, ← map_mul, Polynomial.algebraMap_eq, add_sub_cancel_left, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ r.ne_zero, C_1, one_mul]

end Coordinates

section Lift
variable {L k : Type} [Field L] [Field k] [CharP L 2] [CharP k 2]
  {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A : Type} [CommRing A] [Algebra L[X] A] (φ : W₂ k[X])
  (red : GaussSectionReduction v c unit) (chosen : ChartModelEquiv v c a r A (WittAlgebra φ))

local notation "O" => v.valuationSubring

/-- Chart values of an integral algebra over the disc coordinate are integral
over `O⟨w⟩`. -/
theorem discChart_integral {R : Type} [CommRing R] [Algebra O[X] R] [Algebra.IsIntegral O[X] R]
    (ψ : R →+* A) (hψ : ψ.comp (algebraMap O[X] R) = (algebraMap L[X] A).comp (discCoord v a r))
    (x : R) :
    ((algebraMap (unitGaussCompletion v) (finitePullback v a r A)).comp
        (integralGauss v).subtype).IsIntegralElem
      ((canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).restrict (ψ x)) := by
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  have hx : (algebraMap O[X] R).IsIntegralElem x := Algebra.IsIntegral.isIntegral x
  have h1 := hx.map ((canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).restrict.comp ψ)
  have hc : ((canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).restrict.comp ψ).comp
      (algebraMap O[X] R) =
      (((algebraMap (unitGaussCompletion v) (finitePullback v a r A)).comp
        (integralGauss v).subtype).comp (integralPolynomial v)) := by
    rw [RingHom.comp_assoc, hψ, RingHom.comp_assoc, ← coordinate_discCoord, ← RingHom.comp_assoc]
    apply RingHom.ext
    intro p
    change (Algebra.TensorProduct.includeRight : A →ₐ[L[X]] unitGaussCompletion v ⊗[L[X]] A)
      (algebraMap L[X] A (discCoord v a r p)) = _
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    rfl
  rw [hc] at h1
  exact RingHom.IsIntegralElem.of_comp h1

/-- **Chart lift.** -/
theorem discChartLift {R : Type} [CommRing R] [Algebra O[X] R] [Algebra.IsIntegral O[X] R]
    (ψ : R →+* A) (hψ : ψ.comp (algebraMap O[X] R) = (algebraMap L[X] A).comp (discCoord v a r)) :
    ∃ χ : R →+* boundedConstantPullback v c unit (WittAlgebra φ),
      (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic.comp χ =
        (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).restrict.comp ψ :=
  chartFactory φ red chosen ψ (discChart_integral φ red chosen ψ hψ)

end Lift

end Katz.ComponentModel

#print axioms Katz.ComponentModel.discChartLift
