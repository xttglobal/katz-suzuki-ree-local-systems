/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiChartImage.ChartFactory
import GaussChartTransitionContinuity

/-! # Chart lifts reduce the maximal ideal to zero

If `χ : R₀ → B` lifts `ψ : R₀ → A` through the generic map of a canonical chart
model with Witt residue algebra, and `s : O → R₀` makes `R₀` an algebra over the
valuation ring compatibly with the constants of `A`, then `χ ∘ s` sends the
maximal ideal of `O` into the kernel of the reduction `B → D`. This is what
places the reduction of an integral chart in the closed fibre of a model. -/
noncomputable section
namespace Suzuki.ChartImage
open Polynomial Ladic Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable {L k : Type} [Field L] [Field k] [CharP L 2] [CharP k 2]
  {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A : Type} [CommRing A] [Algebra L[X] A] (φ : W₂ k[X])
  (red : GaussSectionReduction v c unit) (chosen : ChartModelEquiv v c a r A (WittAlgebra φ))

/-- The generic map of a canonical chart model with Witt residue algebra is
injective. -/
theorem canonicalGeneric_injective :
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

/-- The generic image of the chart parameter is the scalar. -/
theorem canonicalGeneric_uniformizer (π : L) (small : v π < 1) :
    (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic
        (chartUniformizer v c unit (WittAlgebra φ) π small) =
      (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).restrict
        (algebraMap L[X] A (C π)) := by
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  change chosen.symm (polynomialUnitGaussEmbedding v (C π) ⊗ₜ[k[X]] (1 : WittAlgebra φ)) =
    (Algebra.TensorProduct.includeRight : A →ₐ[L[X]] unitGaussCompletion v ⊗[L[X]] A)
      (algebraMap L[X] A (C π))
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  have h1 : (polynomialUnitGaussEmbedding v (C π) ⊗ₜ[k[X]] (1 : WittAlgebra φ)) =
      algebraMap (unitGaussCompletion v) (constantPullback v c (WittAlgebra φ))
        (polynomialUnitGaussEmbedding v (C π)) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [h1, AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  congr 1
  change _ = polynomialUnitGaussEmbedding v (aeval (C a + C (r : L) * X) (C π))
  rw [aeval_C]
  rfl

/-- A chart lift sends small scalars into the reduction kernel. -/
theorem chartLift_scalar_reduce {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* A)
    (χ : R₀ →+* boundedConstantPullback v c unit (WittAlgebra φ))
    (hχ : (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic.comp χ =
      (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).restrict.comp ψ)
    (s : v.valuationSubring →+* R₀)
    (hs : ∀ o, ψ (s o) = algebraMap L[X] A (C (o : L)))
    (o : v.valuationSubring) (ho : v (o : L) < 1) :
    (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).reduce (χ (s o)) = 0 := by
  by_cases h0 : (o : L) = 0
  · have : o = 0 := Subtype.ext h0
    rw [this, map_zero, map_zero, map_zero]
  have hχo : χ (s o) = chartUniformizer v c unit (WittAlgebra φ) (o : L) ho := by
    apply canonicalGeneric_injective φ red chosen
    rw [canonicalGeneric_uniformizer]
    have := RingHom.congr_fun hχ (s o)
    simp only [RingHom.comp_apply] at this
    rw [this, hs]
  rw [hχo]
  exact canonicalChart_uniformizer_reduces red chosen (o : L) ho

end Suzuki.ChartImage
