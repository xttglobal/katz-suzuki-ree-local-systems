/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeOriginChart
import Full.Mathlib.KernelBridge

/-! # The origin constant model on the residue generators

`originConstZ`, `originConstW`: the origin constant model sends `1 ⊗ (1 ⊗ t)` to `1 ⊗ t` and
`1 ⊗ (W ⊗ 1)` to `W ⊗ 1`. These are the hypotheses `hcZ`, `hcW` of `originChart`
(`ReeOriginChart.lean`), stated with the same text in the same context.

`reeOriginConstantModel` is by definition
`reeTensorScalarExtension (gaussianScalarExtension X (φ X) h) (kummerScalarExtension X (φ X) h)`.

**How the kernel check is kept cheap.** The two factors are defined through a cast along the phase
equation `h`. The kernel must never evaluate an application of them, because that means deciding
`h` by polynomial computation. So the computation is done in generic lemmas, `genTensorValue` and
`genOneValue`, where the factors are variables. Their instances at the origin take the generators'
values from `gaussianScalarExtension_root` and `kummerScalarExtension_root`. `kernel_bridge` then
moves to the hand-written statement along unapplied leaf equalities
(`Full/Mathlib/KernelBridge.lean`).

Measured on 2026-12-05. A version that rewrote with the same lemmas inside the concrete key failed
the kernel even at 1.6M heartbeats; the kernel diagnostics showed it unfolding
`AddMonoidAlgebra.coeffEquiv` and `unitGaussPolynomial`. This version checks in seconds. -/

noncomputable section
namespace Ree.ComponentModel.OriginChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
  Katz.ComponentModel Katz.ComponentModel.OriginAffine Ree.LaurentTower Ree.InfinityChart Ree
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

local instance originConstValuesFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

section Generic
variable {R T C K C' K' : Type} [CommRing R] [CommRing T] [Algebra R T]
    [CommRing C] [CommRing K] [Algebra R C] [Algebra R K]
    [CommRing C'] [CommRing K'] [Algebra T C'] [Algebra T K']

/-- The value of a tensor scalar extension on `1 ⊗ (y ⊗ z)`, from the values of the two factors.
Generic in the factors, so the kernel never unfolds them. -/
theorem genTensorValue (ec : T ⊗[R] C ≃ₐ[T] C') (ek : T ⊗[R] K ≃ₐ[T] K') (y : C) (z : K)
    (c' : C') (k' : K') (hc : ec ((1 : T) ⊗ₜ[R] y) = c') (hk : ek ((1 : T) ⊗ₜ[R] z) = k') :
    reeTensorScalarExtension ec ek ((1 : T) ⊗ₜ[R] (y ⊗ₜ[R] z)) = c' ⊗ₜ[T] k' := by
  rw [reeTensorScalarExtension_tmul, hc, hk]

/-- `ec (1 ⊗ 1) = 1`, generic in `ec`. -/
theorem genOneValue (ec : T ⊗[R] C ≃ₐ[T] C') : ec ((1 : T) ⊗ₜ[R] (1 : C)) = 1 := by
  rw [← Algebra.TensorProduct.one_def, map_one]

end Generic

section Constant
variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (v : Valuation L NNReal) (constants : k →+* L)

local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "AC" => PrimeASAlgebra 3 (X : k[X])
local notation "AQ" => QuadraticKummerAlgebra (X : k[X])

local instance originConstValuesGaussNontrivial : Nontrivial G := by
  refine nontrivial_of_ne (1 : G) 0 ?_
  intro h
  have h1 := unitGaussCoordinateNorm_one v
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- `hcZ`: the origin constant model sends `1 ⊗ (1 ⊗ t)` to `1 ⊗ t`. -/
theorem originConstZ :
    reeOriginConstantModel v constants
        (cR (v := v) (c := constants) (D := OriginResidue k)
          ((1 : AC) ⊗ₜ[k[X]] quadraticKummerGenerator (X : k[X]))) =
      (1 : PrimeASAlgebra 3 (φ X)) ⊗ₜ[G] quadraticKummerGenerator (φ X) := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  have key := genTensorValue
    (gaussianScalarExtension (X : k[X]) (φ X) (phase_origin v constants))
    (kummerScalarExtension (X : k[X]) (φ X) (phase_origin v constants))
    (1 : AC) (quadraticKummerGenerator (X : k[X]))
    (1 : PrimeASAlgebra 3 (φ X)) (quadraticKummerGenerator (φ X))
    (genOneValue _)
    (kummerScalarExtension_root _ _ _)
  kernel_bridge key

/-- `hcW`: the origin constant model sends `1 ⊗ (W ⊗ 1)` to `W ⊗ 1`. -/
theorem originConstW :
    reeOriginConstantModel v constants
        (cR (v := v) (c := constants) (D := OriginResidue k)
          (primeASGenerator 3 (X : k[X]) ⊗ₜ[k[X]] (1 : AQ))) =
      primeASGenerator 3 (φ X) ⊗ₜ[G] (1 : QuadraticKummerAlgebra (φ X)) := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  have key := genTensorValue
    (gaussianScalarExtension (X : k[X]) (φ X) (phase_origin v constants))
    (kummerScalarExtension (X : k[X]) (φ X) (phase_origin v constants))
    (primeASGenerator 3 (X : k[X])) (1 : AQ)
    (primeASGenerator 3 (φ X)) (1 : QuadraticKummerAlgebra (φ X))
    (gaussianScalarExtension_root _ _ _)
    (genOneValue _)
  kernel_bridge key

end Constant

end Ree.ComponentModel.OriginChart

#print axioms Ree.ComponentModel.OriginChart.originConstZ
#print axioms Ree.ComponentModel.OriginChart.originConstW
