/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.GaussChartLift

/-! # Three facts on the canonical chart model

For `m = canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen`:

* `canonical_generic_algebraMap`: `m.generic (i ⊗ 1) = i` for `i ∈ O⟨w⟩`;
* `canonical_generic_injective`;
* `canonical_reduce_algebraMap`: `m.reduce (i ⊗ 1) = red(i)`, and `red(i) = 0` when `‖i‖ < 1`
  (`gaussReduce_of_norm_lt_one`). -/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Katz.GaussChartSpecialization Suzuki Suzuki.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable {L k : Type} [Field L] [Field k] [CharP L 2] [CharP k 2]
  {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A : Type} [CommRing A] [Algebra L[X] A] (φ : W₂ k[X])
  (red : GaussSectionReduction v c unit) (chosen : ChartModelEquiv v c a r A (WittAlgebra φ))

theorem canonical_generic_algebraMap (i : integralGauss v) :
    (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic
        (algebraMap (integralGauss v) (boundedConstantPullback v c unit (WittAlgebra φ)) i) =
      algebraMap (unitGaussCompletion v) (finitePullback v a r A) (i : unitGaussCompletion v) := by
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  let inclusion : integralGauss v →ₐ[k[X]] unitGaussCompletion v :=
    { toRingHom := (integralGauss v).subtype
      commutes' := fun _ => rfl }
  change chosen.symm ((Algebra.TensorProduct.map inclusion (AlgHom.id k[X] (WittAlgebra φ)))
    (i ⊗ₜ 1)) = _
  rw [Algebra.TensorProduct.map_tmul, map_one]
  change chosen.symm (algebraMap (unitGaussCompletion v) _ (i : unitGaussCompletion v)) = _
  rw [AlgEquiv.commutes]

theorem canonical_generic_injective :
    Function.Injective (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic := by
  haveI : CharP (integralGauss v) 2 := integralGauss_charP c unit
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  let inclusion : integralGauss v →ₐ[k[X]] unitGaussCompletion v :=
    { toRingHom := (integralGauss v).subtype
      commutes' := fun _ => rfl }
  let G := (Algebra.TensorProduct.map inclusion (AlgHom.id k[X] (WittAlgebra φ))).toRingHom
  have hG : IntegrallyClosedImage G :=
    tensorMap_integrallyClosed φ inclusion (integralGauss_integrallyClosed v)
  have hgen : (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic =
      chosen.symm.toRingHom.comp G := rfl
  rw [hgen]
  exact chosen.symm.injective.comp hG.1

theorem canonical_reduce_algebraMap (i : integralGauss v) :
    (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).reduce
        (algebraMap (integralGauss v) (boundedConstantPullback v c unit (WittAlgebra φ)) i) =
      algebraMap k[X] (WittAlgebra φ) (red.reduce i) := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  let red' : integralGauss v →ₐ[k[X]] k[X] :=
    { toRingHom := red.reduce
      commutes' := fun p => RingHom.congr_fun red.fixesSection p }
  change (Algebra.TensorProduct.lid k[X] (WittAlgebra φ))
    ((Algebra.TensorProduct.map red' (AlgHom.id k[X] (WittAlgebra φ))) (i ⊗ₜ 1)) = _
  rw [Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.lid_tmul,
    Algebra.algebraMap_eq_smul_one]
  rfl

theorem gaussReduce_of_norm_lt_one (i : integralGauss v) (hi : ‖(i : unitGaussCompletion v)‖ < 1) :
    red.reduce i = 0 := by
  have hmem : i ∈ RingHom.ker red.reduce := by
    rw [red.kernel]
    exact hi
  exact hmem

end Katz.ComponentModel

#print axioms Katz.ComponentModel.canonical_generic_injective
#print axioms Katz.ComponentModel.canonical_reduce_algebraMap
#print axioms Katz.ComponentModel.gaussReduce_of_norm_lt_one
