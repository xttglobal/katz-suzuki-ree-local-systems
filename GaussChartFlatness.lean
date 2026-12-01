/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartGenericFiber
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree

/-! Flatness over the valuation ring for the bounded constant models used
in the Suzuki and Ree chart comparisons. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial
open scoped TensorProduct
variable {L k : Type} [Field L] [Field k] (v : Valuation L NNReal)

/-- The coefficient map from the valuation ring into the bounded disc. -/
def integralGaussCoefficient : v.valuationSubring →+* integralGauss v :=
  (((polynomialUnitGaussEmbedding v).comp (Polynomial.C : L →+* L[X])).comp
    v.valuationSubring.toSubring.subtype).codRestrict (integralGauss v) (fun x => by
      change ‖polynomialUnitGaussEmbedding v (C (x : L))‖ ≤ 1
      rw [polynomialUnitGaussEmbedding_norm, gaussNorm_C]
      exact_mod_cast x.property)

/-- Multiplication by a nonzero integral scalar is injective because it is
invertible in the generic disc algebra. The valuation-ring flatness criterion
therefore applies, also when the value group is nondiscrete. -/
theorem integralGauss_flat :
    letI := (integralGaussCoefficient v).toAlgebra
    Module.Flat v.valuationSubring (integralGauss v) := by
  letI := (integralGaussCoefficient v).toAlgebra
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    let f := (polynomialUnitGaussEmbedding v).comp (Polynomial.C : L →+* L[X])
    have mul : f (r : L) * (x : unitGaussCompletion v) = 0 :=
      congrArg (fun y : integralGauss v => (y : unitGaussCompletion v)) h
    have unit : IsUnit (f (r : L)) := (isUnit_iff_ne_zero.mpr
      (show (r : L) ≠ 0 from fun eq => hr (Subtype.ext eq))).map f
    exact Subtype.ext (unit.mul_right_inj.mp (mul.trans (mul_zero _).symm))

/-- For a residue chart flat over the polynomial line, its bounded base
change is flat over the valuation ring with the coefficient map. -/
theorem boundedChart_flat (constants : k →+* L)
    (unit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
    (D : Type) [CommRing D] [Algebra k[X] D] [Module.Flat k[X] D] :
    letI := (integralGaussConstants v constants unit).toAlgebra
    let B := integralGauss v ⊗[k[X]] D
    letI := (integralGaussCoefficient v).toAlgebra
    Module.Flat v.valuationSubring B := by
  letI := (integralGaussConstants v constants unit).toAlgebra
  let B := integralGauss v ⊗[k[X]] D
  letI := (integralGaussCoefficient v).toAlgebra
  letI := integralGauss_flat v
  exact Module.Flat.trans v.valuationSubring (integralGauss v) B

end Katz.GaussChartSpecialization
