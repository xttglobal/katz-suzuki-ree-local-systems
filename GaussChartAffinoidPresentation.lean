/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartAlgebraization
import AdicSurjectivePresentation
import Mathlib.RingTheory.FiniteType

/-! Strict affinoid presentation of the bounded charts. The valuation
ring may be nondiscrete. A finite set of algebra generators of the
affine residue curve gives a continuous surjection from a finite
restricted power-series algebra, with its coefficients. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct AdicCompletion
open scoped TensorProduct
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 155000
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

abbrev restrictedPolynomials (O : Type) [CommRing O] (π : O) (n : ℕ) :=
  AdicCompletion (Ideal.span {(MvPolynomial.C π : MvPolynomial (Fin n) O)}) (MvPolynomial (Fin n) O)

variable {L k : Type} [Field L] [Field k] (v : Valuation L NNReal) (c : k →+* L)
    (unit : ∀ x : k, x ≠ 0 → v (c x) = 1) (D : Type) [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "O" => v.valuationSubring
local notation "B" => boundedConstantPullback v c unit D
local notation "C₀" => constantAlgebraicChart v c unit D
local notation "p" => (⟨π,small.le⟩ : O)
local notation "J" => constantChartIdeal v c unit D π small
local notation "H" => Ideal.span {chartUniformizer v c unit D π small}
local notation "iso" => boundedChart_as_algebraic_completion v c unit D π nz small

theorem formalAlgebraization_coeff (b : O) (a : D) :
    letI := (chartConstantLift v c unit).toAlgebra
    letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
    letI := (integralGaussConstants v c unit).toAlgebra
    iso (algebraMap C₀ (AdicCompletion J C₀) (b ⊗ₜ[k] a)) =
      integralGaussCoefficient v b ⊗ₜ[k[X]] a := by
  letI := (chartConstantLift v c unit).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  letI := (integralGaussConstants v c unit).toAlgebra
  letI : IsAdicComplete H B := boundedChart_complete v c unit D π nz small
  apply (AdicCompletion.ofAlgEquiv H).injective
  apply AdicCompletion.ext_evalₐ
  intro m
  change evalₐ H m (of H B _) = evalₐ H m (of H B _)
  rw [evalₐ_of,evalₐ_of,boundedChart_as_algebraic_completion_mod]
  change formalLevelComparison v c unit D π nz small m (evalₐ J m (of J C₀ _)) = _
  rw [evalₐ_of]
  exact formalLevelComparison_tmul v c unit D π nz small m b a

include nz in
theorem boundedChart_restrictedPresentation :
    letI := (integralGaussConstants v c unit).toAlgebra
    ∃ (n : ℕ) (f : restrictedPolynomials O p n →+* B), Function.Surjective f ∧
      ∀ b : O, f (algebraMap (MvPolynomial (Fin n) O) _ (MvPolynomial.C b)) =
        integralGaussCoefficient v b ⊗ₜ[k[X]] (1:D) := by
  letI := (chartConstantLift v c unit).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  let comparison := boundedChart_as_algebraic_completion v c unit D π nz small
  letI : IsScalarTower k k[X] D := IsScalarTower.of_algebraMap_eq' rfl
  letI := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra.FiniteType k D := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have ft : Algebra.FiniteType O C₀ := inferInstanceAs (Algebra.FiniteType O (O ⊗[k] D))
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ft
  let P := MvPolynomial (Fin n) O
  let I := Ideal.span {(MvPolynomial.C p : P)}
  have coeff (b : O) : f (MvPolynomial.C b) = b ⊗ₜ[k] (1:D) := f.commutes b
  have mapped : I.map f.toRingHom = J := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun z : C₀ => Ideal.span {z}) (coeff p)
  let g := adicPresentationMap f.toRingHom I J mapped
  refine ⟨n,comparison.toRingHom.comp g,comparison.surjective.comp (adicPresentationMap_surjective _ _ _ mapped (Submodule.fg_span_singleton _) hf),?_⟩
  intro b
  change comparison (g (algebraMap P _ (MvPolynomial.C b))) = _
  rw [adicPresentationMap_of,show f.toRingHom (MvPolynomial.C b) = b ⊗ₜ[k] (1:D) from coeff b]
  exact formalAlgebraization_coeff v c unit D π nz small b 1

end Katz.GaussChartSpecialization
